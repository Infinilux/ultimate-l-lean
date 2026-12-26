import UltimateL_WoodinGHLarsonSliceSound

/-! Retaining the stated closure functions preserves a global filter and
its exact name on the chosen slice, not just the realized point. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem gh_larson_restrict_named_filter
    {w P Q B τ D Y G x : M.Domain}
    (sub : M.MemberSubset Y D)
    (g : GhLarsonFilterOn P Q B D G) (v : GhLarsonValueOn w τ G x)
    (some : ∃ p, M.mem p G ∧ M.mem p Y)
    (directed : ∀ p q, M.mem p G → M.mem p Y → M.mem q G → M.mem q Y →
      ∃ r, M.mem r G ∧ M.mem r Y ∧ Rd_entry_d r p Q ∧ Rd_entry_d r q Q)
    (rows : ∀ i, M.mem i Y → ∀ D', Rd_entry_d i D' B →
      ∃ p, M.mem p G ∧ M.mem p Y ∧ M.mem p D')
    (digits : ∀ i a, Rd_entry_d i a x →
      ∃ p, M.mem p G ∧ M.mem p Y ∧ GhLarsonNamePair τ p i a) :
    ∃ G', (∀ p, M.mem p G' ↔ M.mem p G ∧ M.mem p Y) ∧
      GhLarsonFilterOn P Q B Y G' ∧ GhLarsonValueOn w τ G' x := by
  obtainₛ G',gg := ⟪p ∈ G | p ∈ Y⟫
  refine ⟨G',gg,⟨fun p pg => g.1 p ((gg p).mp pg).1,
    fun p pg => ((gg p).mp pg).2,some.imp fun p pg => (gg p).mpr pg,?_,?_,?_⟩,?_⟩
  · intro p pg q qp qy pq
    exact (gg q).mpr ⟨g.2.2.2.1 p ((gg p).mp pg).1 q qp (sub q qy) pq,qy⟩
  · intro p pg q qg
    obtain ⟨r,rg,ry,rp,rq⟩ := directed p q ((gg p).mp pg).1 ((gg p).mp pg).2
      ((gg q).mp qg).1 ((gg q).mp qg).2
    exact ⟨r,(gg r).mpr ⟨rg,ry⟩,rp,rq⟩
  · intro i iy D' dd
    obtain ⟨p,pg,py,pd⟩ := rows i iy D' dd
    exact ⟨p,(gg p).mpr ⟨pg,py⟩,pd⟩
  · intro i a
    refine ⟨?_,?_⟩
    · intro ia
      obtain ⟨p,pg,py,pa⟩ := digits i a ia
      exact ⟨((v i a).mp ia).1,p,(gg p).mpr ⟨pg,py⟩,pa⟩
    · rintro ⟨iw,p,pg,pa⟩
      exact (v i a).mpr ⟨iw,p,((gg p).mp pg).1,pa⟩

include Z in
theorem gh_larson_global_sound_from_closed_slices
    {w P Q B τ D E : M.Domain}
    (slices : ∀ G x, GhLarsonFilterOn P Q B D G → Fn0_d w w x →
      GhLarsonValueOn w τ G x → ∃ Y, M.MemberSubset Y D ∧
        (∃ p, M.mem p G ∧ M.mem p Y) ∧
        (∀ p q, M.mem p G → M.mem p Y → M.mem q G → M.mem q Y →
          ∃ r, M.mem r G ∧ M.mem r Y ∧ Rd_entry_d r p Q ∧ Rd_entry_d r q Q) ∧
        (∀ i, M.mem i Y → ∀ A, Rd_entry_d i A B →
          ∃ p, M.mem p G ∧ M.mem p Y ∧ M.mem p A) ∧
        (∀ i a, Rd_entry_d i a x →
          ∃ p, M.mem p G ∧ M.mem p Y ∧ GhLarsonNamePair τ p i a) ∧
        (∀ G' y, GhLarsonFilterOn P Q B Y G' → Fn0_d w w y →
          GhLarsonValueOn w τ G' y → M.mem y E)) :
    ∀ G x, GhLarsonFilterOn P Q B D G → Fn0_d w w x →
      GhLarsonValueOn w τ G x → M.mem x E := by
  intro G x g xf v
  obtain ⟨Y,sub,some,dir,rows,digits,sound⟩ := slices G x g xf v
  obtain ⟨G',_,gf,vg⟩ := gh_larson_restrict_named_filter Z sub g v some dir rows digits
  exact sound G' x gf xf vg

#print axioms gh_larson_restrict_named_filter
#print axioms gh_larson_global_sound_from_closed_slices
end UltimateL.Intro.RankMarker
