import { LEGAL } from "@/lib/legal";
import { CONTACT_EMAIL } from "@/lib/site";

/** How to reach the people who run the site, for /privacy and /terms. */
export default function LegalContact({ title }: { title: string }) {
  const to = LEGAL.email ?? CONTACT_EMAIL;
  return <p>Write to <a href={`mailto:${to}?subject=${encodeURIComponent(title)}`}>{to}</a>.</p>;
}
