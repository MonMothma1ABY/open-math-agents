/*
  A finite computational proof that h(18) >= 5 in Erdos problem 813.

  g++ -std=c++17 -O3 check18.cpp -o check18
  ./check18

  Suppose G on 18 vertices is K5-free and every seven vertices contain a
  triangle. It has no independent four: the remaining 14 vertices could
  not have an independent triple, as the two parts would then give seven
  triangle-free vertices. But R(3,5) <= 14. Indeed, in a triangle-free
  graph on nine vertices with no independent four, every degree is at most
  three, and at least three by R(3,3) <= 6 on each non-neighborhood. The
  degree sum would be odd. Thus R(3,4) <= 9 and R(3,5) <= 9+5.

  Choose a maximum-degree vertex x, set m=deg(x), B=G[N(x)] and let Y be
  the other 17-m vertices. Then Y has independence number at most two.
  Common non-neighbors of any nonadjacent pair form a clique, hence there
  are at most four. Thus the neighborhoods of the pair cover at least 12
  vertices, and have intersection of size at most 2m-12. In particular
  m >= 6, since a nonadjacent pair exists. Common neighbors of an edge
  induce a triangle-free graph (no K5), so there are at most six.

  Generate B up to relabeling (duplicates allowed). Each proposed B is
  ruled out by cardinality inequalities, sometimes after fixing
  vertices in Y. All computations use bounded integers. An unsuccessful
  inequality search can only force more branching or an unresolved result.
*/
#include <algorithm>
#include <array>
#include <iostream>
#include <stdexcept>
#include <numeric>
#include <set>
#include <utility>
#include <vector>

using namespace std;
using V = vector<int>;
using Integer = long long;

int bit(int i) { return 1 << i; }
int card(int a) { return __builtin_popcount(a); }

// A graph is its vector of adjacency masks. All graphs here have <= 16 vertices.
struct Subsets {
    V edge, triangle, four, independent3, free5, free6;
    explicit Subsets(const V& G) {
        int size = bit(G.size());
        edge.resize(size);
        triangle.resize(size);
        four.resize(size);
        for (int a = 1; a < size; ++a) {
            int i = __builtin_ctz(a);
            int b = a - bit(i);
            int t = b & G[i];
            edge[a] = t || edge[b];
            triangle[a] = edge[t] || triangle[b];
            four[a] = triangle[t] || four[b];
            if (card(a) == 3 && !edge[a]) independent3.push_back(a);
            if (card(a) == 5 && !triangle[a]) free5.push_back(a);
            if (card(a) == 6 && !triangle[a]) free6.push_back(a);
        }
    }
};

V extend(V G, int s) {
    int n = G.size();
    for (int i = 0; i < n; ++i)
        if (s & bit(i)) G[i] |= bit(n);
    G.push_back(s);
    return G;
}

// Sort by refined degree colors. This need only be a permutation: we merge
// two graphs solely when the resulting adjacency vectors are equal.
V relabel(const V& G) {
    int n = G.size();
    V color;
    for (int row : G) color.push_back(card(row));
    while (true) {
        vector<V> labels(n);
        for (int i = 0; i < n; ++i) {
            labels[i].push_back(color[i]);
            for (int j = 0; j < n; ++j)
                if (G[i] & bit(j)) labels[i].push_back(color[j]);
            sort(labels[i].begin()+1, labels[i].end());
        }
        auto palette = labels;
        sort(palette.begin(), palette.end());
        palette.erase(unique(palette.begin(), palette.end()), palette.end());
        if (set<int>(color.begin(), color.end()).size() == palette.size()) break;
        for (int i = 0; i < n; ++i)
            color[i] = lower_bound(palette.begin(), palette.end(), labels[i])
                       - palette.begin();
    }
    V order(n), result(n);
    iota(order.begin(), order.end(), 0);
    stable_sort(order.begin(), order.end(), [&](int i, int j) {
        return color[i] < color[j];
    });
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j)
            if (G[order[i]] & bit(order[j])) result[i] |= bit(j);
    return result;
}

void extensions(const V& B, set<V>& next) {
    // B must be K4-free and have maximum degree <= 6 by the edge bound
    // applied to x and each of its neighbors. Its other two properties
    // are inherited from G. All four conditions are hereditary.
    int n = B.size();
    Subsets subs(B);
    for (int s = 0; s < bit(n); ++s) {
        if (card(s) > 6 || subs.triangle[s]) continue;
        // Reverse deletion of a minimum-degree vertex.
        bool ok = true;
        for (int i = 0; i < n; ++i) {
            int degree = card(B[i]) + ((s >> i) & 1);
            if (degree > 6 || degree < card(s)) ok = false;
        }
        for (int t : subs.independent3) if (!(s & t)) ok = false;
        for (int q : subs.free6) if (!subs.edge[s & q]) ok = false;
        if (ok) next.insert(relabel(extend(B, s)));
    }
}

struct Row {
    int bound;
    V indices;
};
using Matrix = vector<Row>;

// Each row (b,I) requires sum_{i in I} n_i <= b where n_i counts how many
// of the d remaining vertices use column i. Thus sum_i n_i = d. We look for
// nonnegative integer weights so every column coefficient is at least L
// and the sum of weighted bounds is less than d*L.
// We also exploit noncontradictory weights: at least one column used must
// have coefficient <= (weighted sum of bounds)/d. We branch on a vertex
// attaining the minimum coefficient used, choosing weights that give few
// options. Return their count, with the masks in coefficient order.
int choices(const Matrix& rows, V& masks, int d, int F, int budget) {
    int size = masks.size();
    if (!size) return 0;
    vector<V> column(size);
    for (int r = 0; r < int(rows.size()); ++r) {
        auto& [b, indices] = rows[r];
        if (b < 0 || (int(indices.size()) == size && b < d)) return 0;
        for (int j : indices) column[j].push_back(r);
    }

    // Default inequality counts remaining edges between B and Y.
    int count = 0;
    for (int s : masks) if (d * card(s & F) <= budget) ++count;
    if (!count) return 0;
    vector<Integer> weight(rows.size()), score(size), best;
    Integer cost = 0;
    for (int step = 0; step < 200; ++step) {
        int j = min_element(score.begin(), score.end()) - score.begin();
        if (d * score[j] > cost) {
            count = 0;
            best = weight;
            break;
        }
        if (step % 4 == 0) {
            int small = 0;
            for (Integer q : score) if (d*q <= cost) ++small;
            if (small < count) {
                count = small;
                best = weight;
            }
        }
        // At most 200 increments and each weight stays under 30 million.
        // Fewer than 8000 rows and d <= 11 keep all sums within 64 bits.
        for (int r : column[j]) {
            Integer delta = weight[r] > 10000000 ? 1 :
                (weight[r]/8 + 1) * (12 / max(1, rows[r].bound));
            weight[r] += delta;
            cost += delta * rows[r].bound;
            for (int i : rows[r].indices) score[i] += delta;
        }
    }
    // Independently recompute the chosen inequality and the actual number
    // of branches. Only these recomputed values affect the proof.
    vector<Integer> coeff(size);
    Integer total = 0;
    if (best.empty()) {
        total = budget;
        for (int i = 0; i < size; ++i) coeff[i] = card(masks[i] & F);
    } else {
        for (int r = 0; r < int(rows.size()); ++r) {
            if (best[r] < 0 || best[r] > 30000000)
                throw logic_error("invalid certificate weight");
            if (!best[r]) continue;
            total += best[r] * rows[r].bound;
            for (int i : rows[r].indices) coeff[i] += best[r];
        }
    }
    int verified = 0;
    for (Integer c : coeff) if (d*c <= total) ++verified;
    if (count != verified) throw logic_error("invalid certificate");
    if (!verified) return 0;
    V order(size);
    iota(order.begin(), order.end(), 0);
    sort(order.begin(), order.end(), [&](int i, int j) {
        return coeff[i] < coeff[j] || (coeff[i] == coeff[j] && masks[i] < masks[j]);
    });
    V result;
    for (int i : order) result.push_back(masks[i]);
    masks = move(result);
    return verified;
}

// H consists of B (the first m vertices) and h previously fixed vertices of Y.
// x is kept implicit. A mask s is the neighborhood in H of a remaining vertex.
// Return zero for failure, else one plus the maximum number of fixed vertices.
int exclude(const V& H, int m, int budget, V candidates = {}, int h = 0) {
    int n = H.size(), d = 17 - n, U = bit(n)-1, F = bit(m)-1, K = 2*m-12;
    if (d <= 0) return 0;
    // A cap (p,b) limits how many masks contain p. An omission (p,b) limits
    // how many avoid p. Subtract the contributions from H and x.
    vector<pair<int,int>> caps, omissions;
    for (int i = 0; i < n; ++i) {
        caps.emplace_back(bit(i), m - (i < m) - card(H[i]));
        if (i >= m) { // Common non-neighbors of x and i.
            int missing = U & ~(H[i] | F | bit(i));
            omissions.emplace_back(bit(i), 4 - card(missing));
        }
        for (int j = 0; j < i; ++j) {
            int p = bit(i) | bit(j);
            bool edge = H[i] & bit(j);
            int common = card(H[i] & H[j]) + (i < m && j < m);
            caps.emplace_back(p, (edge ? 6 : K) - common);
            if (!edge) {
                int missing = U & ~(H[i] | H[j] | p);
                omissions.emplace_back(p, 4 - (i >= m && j >= m) - card(missing));
            } else {
                // Common neighbors in Y of a triangle are independent.
                for (int k = 0; k < j; ++k)
                    if (H[i] & H[j] & bit(k)) caps.emplace_back(p | bit(k), 2);
            }
        }
    }
    V banned, needed;
    for (auto [p,b] : caps) {
        if (b < 0) return h+1;
        if (!b) banned.push_back(p);
    }
    for (auto [p,b] : omissions) {
        if (b < 0) return h+1;
        if (!b) needed.push_back(p);
    }
    // At the root, masks have size at most K by common neighbors with x.
    // Subsequently this bound on their first m bits is inherited.
    if (!h)
        for (int s = 0; s <= U; ++s) if (card(s) <= K) candidates.push_back(s);
    V masks;
    for (int s : candidates) {
        // Degree bound and common non-neighbors with x.
        if (card(s & F) > budget || card(s) > m || card(U & ~(s | F)) > 4) continue;
        bool ok = true;
        for (int p : banned) if ((s & p) == p) { ok = false; break; }
        for (int p : needed) if (!(s & p)) { ok = false; break; }
        if (ok) masks.push_back(s);
    }
    if (masks.empty()) return h+1;

    // Include triangle-free sets containing x: q+x is triangle-free iff
    // q is triangle-free and its intersection with B is independent.
    // No remaining vertex sees x, so x can be omitted from their masks.
    int newest = h ? bit(n-1) : 0;
    V edge(U+1), triangle(U+1), free5, free6, independent;
    for (int a = 1; a <= U; ++a) {
        int i = __builtin_ctz(a), b = a-bit(i), t = b & H[i];
        edge[a] = t || edge[b];
        triangle[a] = edge[t] || triangle[b];
        if (triangle[a]) continue;
        if (card(a) == 5 || (card(a) == 4 && !edge[a & F])) free5.push_back(a);
        // Sets missing the newest vertex were already checked in the parent.
        if (h && !(a & newest)) continue;
        if (!edge[a] && (card(a) == 3 || (card(a) == 2 && !(a & F))))
            independent.push_back(a);
        if (card(a) == 6 || (card(a) == 5 && !edge[a & F])) free6.push_back(a);
    }
    V valid;
    for (int s : masks) {
        // No K4 in the mask. At the root B itself is K4-free.
        if (h && (s & newest) && triangle[s & H.back()]) continue;
        bool ok = true;
        for (int t : independent) if (!(s & t)) { ok = false; break; }
        if (!ok) continue;
        for (int q : free6) if (!edge[q & s]) { ok = false; break; }
        if (ok) valid.push_back(s);
    }
    masks = move(valid);
    if (masks.empty()) return h+1;
    Matrix rows;
    auto row = [&](int b, auto condition) {
        if (b >= d) return;
        Row r{b, {}};
        for (int j = 0; j < int(masks.size()); ++j)
            if (condition(masks[j])) r.indices.push_back(j);
        if (!r.indices.empty()) rows.push_back(move(r));
    };
    for (auto [p,b] : caps) if (b) row(b, [&](int s) { return (s & p) == p; });
    for (auto [p,b] : omissions) if (b) row(b, [&](int s) { return !(s & p); });
    // Any two vertices that see no edge of a triangle-free five-set q must
    // be adjacent, or their union with q would be triangle-free.
    for (int q : free5) row(4, [&](int s) { return !edge[q & s]; });
    int count = choices(rows, masks, d, F, budget);
    if (!count) return h+1;
    if (d == 1) return 0;

    // Choose a vertex of minimum column index among the remaining vertices.
    // By the verified inequality it is among the first count columns.
    // Every other vertex uses this index or a later one. Both choices for
    // adjacency to the new vertex are available; repeated masks are allowed.
    int result = h+1;
    for (int i = 0; i < count; ++i) {
        int s = masks[i];
        V child;
        for (int j = i; j < int(masks.size()); ++j) {
            child.push_back(masks[j]);
            child.push_back(masks[j] | bit(n));
        }
        int sub = exclude(extend(H, s), m, budget-card(s & F), move(child), h+1);
        if (!sub) return 0;
        result = max(result, sub);
    }
    return result;
}

int main() {
    set<V> family{V{}};
    cout << "m  tuples  excluded with number of fixed outside vertices from 0 to 10" << endl;
    for (int m = 1; m <= 13; ++m) {
        set<V> next;
        for (const V& B : family) extensions(B, next);
        family.swap(next);
        array<int,12> count{};
        if (m >= 6) {
            for (const V& B : family) {
                // Sum of remaining degree capacities on vertices of B.
                int budget = m*(m-1);
                for (int row : B) budget -= card(row);
                int level = exclude(B, m, budget);
                if (level == 0) {
                    cerr << "Unresolved neighborhood at m = " << m << endl;
                    return 1;
                }
                ++count[level];
                if(m>=10&&accumulate(count.begin(),count.end(),0)%1000==0)cerr<<m<<' '<<accumulate(count.begin(),count.end(),0)<<endl;
            }
        }
        cout << m << "  " << family.size();
        if (m >= 6) for (int j = 1; j <= 11; ++j) cout << "  " << count[j];
        cout << endl;
    }
    // Any larger B would have an admissible induced subgraph of order 13.
    if (!family.empty()) {
        cerr << "Larger neighborhoods still require checking." << endl;
        return 1;
    }
    cout << "All cases excluded. Therefore h(18) >= 5." << endl;
}
