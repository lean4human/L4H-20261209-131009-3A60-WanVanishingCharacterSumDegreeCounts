-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.CharacterSums.WanDegreeCounts

theorem wishpool_solution : wishpool_target_prop := by
  intro p F _ _ _ _ ψ hψ
  obtain ⟨hCumulative, hZero, hExact, hLast⟩ :=
    D5.S3.CharacterSums.WanDegreeCounts.problem_5_2 (F := F) ψ hψ
  exact ⟨fun r _ => hCumulative r, hZero, fun r _ => hExact r, hLast⟩
