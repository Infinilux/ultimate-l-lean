import ColumnCapsuleAnchorRules
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
/-- The fixed old diagram is a predecessor-closed literal subgraph,
not merely an elementary embedding with mutable old nodes. -/
theorem vp_numeric_anchor_pass {w A E k f D R D₀ R₀ : M.Domain}
    {n} {φ : Nr_formula n} (p : Kq_num_program_d w A E k φ)
    (ff : Fn0_d w w f) (d₀ : M.MemberSubset D₀ w)
    (dom : Nr_bits_read_d A k f p.one w p.dt D)
    (edges : Nr_bits_read_d A k f p.one (p.X 1) p.rt R) :
    (¬(vpNumericDomainRule A D₀ A k p.dt p.one).reject_d f ∧
      ¬(vpNumericEdgeRule A w D₀ R₀ A k p.rt p.one).reject_d f) ↔
      M.MemberSubset D₀ D ∧ ∀i j,M.mem i w→M.mem j D₀→(Rd_entry_d i j R↔Rd_entry_d i j R₀) := by
  have dtw := p.tag_mem p.dt (.head _)
  have rtw := p.tag_mem p.rt (.tail _ (.head _))
  constructor
  · rintro ⟨noD,noR⟩
    refine ⟨?_,?_⟩
    · intro i i₀
      obtain ⟨v,c,key,cv⟩ := nr_tag_value_exists_l J.total p.num p.iso ff
        (fun r kr=>p.keys p.dt i r dtw (p.naturals i (d₀ i i₀)) kr)
      have eq := nr_bit_eq_l Z.1 p.iso ff dom (d₀ i i₀) ⟨c,key,cv⟩
      apply eq.mp
      apply Classical.byContradiction
      intro ne
      exact noD ((vp_numeric_domain_reject Z).mpr ⟨i,c,v,p.naturals i (d₀ i i₀),
        p.naturals c (ff.bound_l cv).1,p.naturals v (ff.bound_l cv).2,⟨i₀,key,ne⟩,cv⟩)
    · intro i j iw j₀
      obtain ⟨r,rp⟩ := J.total i j
      have rX := (p.grid.square_l r).mpr ⟨i,iw,j,d₀ j j₀,rp⟩
      obtain ⟨v,c,key,cv⟩ := nr_tag_value_exists_l J.total p.num p.iso ff
        (fun q qr=>p.keys p.rt r q rtw (p.rows 1 r rX) qr)
      have eq := nr_edge_eq_l Z.1 p.iso ff p.grid edges iw (d₀ j j₀) rp ⟨c,key,cv⟩
      have bad : ¬ ((Rd_entry_d i j R₀ ∧ v ≠ p.one)∨(¬Rd_entry_d i j R₀ ∧ v=p.one)) := by
        intro contra
        exact noR ((vp_numeric_edge_reject Z).mpr ⟨i,j,r,c,v,p.naturals i iw,p.naturals j (d₀ j j₀),
          p.rows 1 r rX,p.naturals c (ff.bound_l cv).1,p.naturals v (ff.bound_l cv).2,⟨iw,j₀,rp,key,contra⟩,cv⟩)
      refine eq.symm.trans ⟨fun h=>Classical.byContradiction (fun no=>bad (.inr ⟨no,h⟩)),
        fun h=>Classical.byContradiction (fun no=>bad (.inl ⟨h,no⟩))⟩
  · rintro ⟨sub,same⟩
    refine ⟨?_,?_⟩
    · intro bad
      obtain ⟨i,c,v,_,_,_,fail,cv⟩ := (vp_numeric_domain_reject Z).mp bad
      obtain ⟨i₀,key,ne⟩ := fail
      exact ne ((nr_bit_eq_l Z.1 p.iso ff dom (d₀ i i₀) ⟨c,key,cv⟩).mpr (sub i i₀))
    · intro bad
      obtain ⟨i,j,r,c,v,_,_,_,_,_,fail,cv⟩ := (vp_numeric_edge_reject Z).mp bad
      obtain ⟨iw,j₀,rp,key,h⟩ := fail
      have eq := (nr_edge_eq_l Z.1 p.iso ff p.grid edges iw (d₀ j j₀) rp ⟨c,key,cv⟩).trans (same i j iw j₀)
      exact h.elim (fun ⟨r,ne⟩=>ne (eq.mpr r)) (fun ⟨no,one⟩=>no (eq.mp one))

include Z in
theorem vp_numeric_root_pass {w A E k f row : M.Domain}
    {n} {φ : Nr_formula n} (p : Kq_num_program_d w A E k φ)
    (ff : Fn0_d w w f) (rowX : M.mem row (p.X n)) :
    ¬(vpNumericRootRule A A k p.root row p.one).reject_d f ↔ Nr_tag_value_d A k f p.root row p.one := by
  have rootw := p.tag_mem p.root (.tail _ (.tail _ (by
    cases φ <;> exact .head _)))
  constructor
  · intro no
    obtain ⟨v,c,key,cv⟩ := nr_tag_value_exists_l J.total p.num p.iso ff
      (fun q qr=>p.keys p.root row q rootw (p.rows n row rowX) qr)
    suffices eq : v=p.one from ⟨c,key,eq ▸ cv⟩
    apply Classical.byContradiction
    intro ne
    exact no ((vp_numeric_root_reject Z).mpr ⟨c,v,p.naturals c (ff.bound_l cv).1,
      p.naturals v (ff.bound_l cv).2,⟨key,ne⟩,cv⟩)
  · intro yes bad
    obtain ⟨c,v,_,_,fail,cv⟩ := (vp_numeric_root_reject Z).mp bad
    obtain ⟨key,ne⟩ := fail
    exact ne (nr_tag_value_unique_l Z.1 p.iso ff ⟨c,key,cv⟩ yes)

#print axioms vp_numeric_anchor_pass
#print axioms vp_numeric_root_pass
end UltimateL.RouteCol

