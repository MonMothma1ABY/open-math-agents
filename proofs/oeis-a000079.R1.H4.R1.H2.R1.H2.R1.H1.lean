import OMAReductions.R_oeis_a000079_R1_H4_R1_H2_R1_H2_R1

-- Step oeis-a000079.R1.H4.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a000079.R1.H4.R1.H2.R1.H2.R1
-- Credit: @MonMothma1ABY

-- The first strict descent is certified even for the excluded input 127.
theorem OMA.solution : OMA.R_oeis_a000079_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hres _
  have hn : n = 31 ∨ n = 63 ∨ n = 127 ∨ n = 159 ∨
      n = 191 ∨ n = 223 ∨ n = 255 ∨ n = 287 := by omega
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨91, by decide +kernel⟩
  · exact ⟨88, by decide +kernel⟩
  · exact ⟨24, by decide +kernel⟩
  · exact ⟨34, by decide +kernel⟩
  · exact ⟨21, by decide +kernel⟩
  · exact ⟨50, by decide +kernel⟩
  · exact ⟨21, by decide +kernel⟩
  · exact ⟨16, by decide +kernel⟩
