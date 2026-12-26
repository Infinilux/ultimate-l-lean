import ColumnVpRankT0
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

theorem vp_growing_ord_exact {B P θ F D κ : M.Domain}
    (rec : M.IsRecursiveSequence I (VpGrowStep (M:=M) B P) F θ)
    (read : ∀x,M.mem x D↔∃a Y,Rd_entry_d a Y F∧M.mem x Y)
    (card : M.IsCardinal I θ) (κθ : M.mem κ θ)
    (stages : ∀a Y,Rd_entry_d a Y F→M.CardinalLessOrEqual I Y κ) :
    ∀a,M.IsOrdinal a→(M.mem a D↔M.mem a θ) := by
  intro a oa
  constructor
  · intro ad
    have ac := vp_growing_member_small Z read (fun b Y by'=>
      by obtain ⟨_,_,_,_,_,_,_,_,_,_,_,yt,_,_⟩ := vp_grow_chart_stage Z rec by'
         exact ⟨yt,stages b Y by'⟩) ad
    have no := ZF.cardinal_not_le_member_l I Z card κθ
    rcases Structure.IsOrdinal.trichotomy Z.1 oa card.1 (KP.difference_exists_d K) (KP.intersection_exists_d K a θ) with eq|lt|gt
    · have he := Z.1.eq_of_same_members _ _ eq
      exact (no (he ▸ ac)).elim
    · exact lt
    · obtain ⟨f,ff⟩ := ZF.exists_inclusionInjection Z I (oa.transitive θ gt)
      obtain ⟨g,gg⟩ := ac
      exact (no (ZF.exists_compositionInjection Z I ff gg)).elim
  · intro aθ
    obtain ⟨Y,aY⟩ := (rec.1.2.2 a).mp aθ
    obtain ⟨_,_,U,_,_,_,uy,_,_,au,_,yt,_,_⟩ := vp_grow_chart_stage Z rec aY
    exact (read a).mpr ⟨a,Y,aY,yt U uy a au⟩

set_predicate VpTaggedPred / vpTaggedPred_m (F P z o p) in M :=
  ⟪(∃q∈F,kpair0_sat_l(p,z,q))∨(∃q∈P,kpair0_sat_l(p,o,q))⟫

theorem vp_tagged_pred_delta {n} (F P z o p : Term n) :
    (vpTaggedPred_m F P z o p).IsDelta0 :=
  .disj (.existsMem _ (kpair0_delta_l ..)) (.existsMem _ (kpair0_delta_l ..))

/-- Every actual bounded restriction of the two tagged predicate tables
belongs to the growing union. The two full tables are not inserted
as rank parameters. -/
theorem vp_growing_tagged_restriction {B P θ F D κ X z o : M.Domain}
    (rec : M.IsRecursiveSequence I (VpGrowStep (M:=M) B P) F θ)
    (read : ∀x,M.mem x D↔∃a Y,Rd_entry_d a Y F∧M.mem x Y)
    (reg : M.IsRegularCardinal I θ) (κθ : M.mem κ θ)
    (limit : ∀a,M.mem a θ→∃b,M.mem b θ∧M.mem a b)
    (stages : ∀a Y,Rd_entry_d a Y F→M.CardinalLessOrEqual I Y κ)
    (pf : M.IsSetRelation I P) (pd : M.IsDomainOf I θ P)
    (tr : M.TransitiveSet D) (cl : Rd_closed_d D)
    (enc : ∀x,M.mem x D→∃U,M.mem U D∧M.TransitiveSet U∧M.mem x U)
    (xd : M.mem X D) (xt : M.TransitiveSet X) (zd : M.mem z D) (od : M.mem o D) :
    ∃G,M.mem G D∧∀p,M.mem p G↔M.mem p X∧VpTaggedPred (M:=M) F P z o p := by
  have exactOrd := vp_growing_ord_exact Z rec read reg.isCardinal κθ stages
  obtainₛ O,orr := ⟪a∈X | Formula.satisfies_isOrdinal_iff(a)⟫ 
  have oθ : M.MemberSubset O θ := fun a ao=>by
    obtain ⟨ax,oa⟩ := (orr a).mp ao
    exact (exactOrd a oa).mp (tr X xd a ax)
  have Xc := vp_growing_member_small Z read (fun a Y ay=>by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,yt,_,_⟩ := vp_grow_chart_stage Z rec ay
    exact ⟨yt,stages a Y ay⟩) xd
  obtain ⟨f,ff⟩ := ZF.exists_inclusionInjection Z I (fun a ao=>((orr a).mp ao).1)
  obtain ⟨g,gg⟩ := Xc
  have Oc := ZF.exists_compositionInjection Z I ff gg
  obtain ⟨b,bθ,bound⟩ := (ZF.small_subset_bounded_l I Z reg oθ κθ Oc).exists_bound
  obtain ⟨a,aθ,ba⟩ := limit b bθ
  have below i (ix : M.mem i X) (io : M.IsOrdinal i) : M.mem i a :=
    (bound i ((orr i).mpr ⟨ix,io⟩)).elim (fun h=>h.symm ▸ ba)
      (fun ib=>(reg.isCardinal.1.mem aθ).transitive b ba i ib)
  obtain ⟨Y,ay⟩ := (rec.1.2.2 a).mp aθ
  obtain ⟨H,L,U,hr,lr,ut,uy,hu,lu,_,_,yt,_,_⟩ := vp_grow_chart_stage Z rec ay
  have yd : M.mem Y D := by
    obtain ⟨b',b'θ,ab'⟩ := limit a aθ
    obtain ⟨V,bV⟩ := (rec.1.2.2 b').mp b'θ
    exact (read Y).mpr ⟨b',V,bV,(vp_grow_chart_mono Z rec ay bV ab').1⟩
  have ud := tr Y yd U uy
  have test p (px : M.mem p X) : VpTaggedPred (M:=M) F P z o p↔VpTaggedPred (M:=M) H L z o p := by
    constructor
    · rintro (⟨q,qf,pz⟩|⟨q,qp,po⟩)
      · have qx := (vp_pair_members_transitive xt px pz).2
        obtain ⟨i,V,qiv⟩ := rec.1.2.1.1 q qf
        have ix := (vp_pair_members_transitive xt qx qiv).1
        have iθ := (rec.1.2.2 i).mpr ⟨V,q,qiv,qf⟩
        obtain ⟨q',qp',qh⟩ := (hr.2 i V).mpr ⟨below i ix (rec.1.1.mem iθ),q,qiv,qf⟩
        exact .inl ⟨q,kpair_unique_l M Z.1 qp' qiv ▸ qh,pz⟩
      · have qx := (vp_pair_members_transitive xt px po).2
        obtain ⟨i,V,qiv⟩ := pf q qp
        have ix := (vp_pair_members_transitive xt qx qiv).1
        have iθ := (pd i).mpr ⟨V,q,qiv,qp⟩
        obtain ⟨q',qp',ql⟩ := (lr.2 i V).mpr ⟨below i ix (rec.1.1.mem iθ),q,qiv,qp⟩
        exact .inr ⟨q,kpair_unique_l M Z.1 qp' qiv ▸ ql,po⟩
    · rintro (⟨q,qh,pz⟩|⟨q,ql,po⟩)
      · obtain ⟨i,V,qiv⟩ := hr.1 q qh
        obtain ⟨q',qp',qf⟩ := ((hr.2 i V).mp ⟨q,qiv,qh⟩).2
        exact .inl ⟨q,kpair_unique_l M Z.1 qp' qiv ▸ qf,pz⟩
      · obtain ⟨i,V,qiv⟩ := lr.1 q ql
        obtain ⟨q',qp',qp⟩ := ((lr.2 i V).mp ⟨q,qiv,ql⟩).2
        exact .inr ⟨q,kpair_unique_l M Z.1 qp' qiv ▸ qp,po⟩
  obtain ⟨W,wd,wt,uw,cov⟩ := rd_finite_enclosed_l K cl ud ut [X,z,o] (by
    intro p h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    exact h.elim (fun e=>enc _ (e ▸ xd)) (fun h=>h.elim (fun e=>enc _ (e ▸ zd)) (fun e=>enc _ (e ▸ od))))
  -- The old enclosure is a subset of the newly amalgamated one.
  have Hmem : M.mem H W := uw H hu
  have Lmem : M.mem L W := uw L lu
  let ρ : Env M 4 := ⟨fun i=>[H,L,z,o].get i,fun _=>z⟩
  let φ : Delta0UnarySchema 4 := {
    code := closedₛ vpTaggedPred_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest
    delta0 := deltaₛ vp_tagged_pred_delta .. }
  have sat p : φ.toUnarySchema.denote ρ p↔VpTaggedPred (M:=M) H L z o p := by
    simp only [φ,ρ,schema_eval,vpTaggedPred_sat_l Z.1]; rfl
  obtain ⟨G,gd,gr⟩ := rd_separation_l K cl tr wd wt φ ρ
    (Fin.cases Hmem (Fin.cases Lmem (Fin.cases (cov z (by simp)) (Fin.cases (cov o (by simp)) (fun i=>i.elim0)))))
    (cov X (by simp))
  exact ⟨G,gd,fun p=>(gr p).trans (and_congr_right fun h=>(sat p).trans (test p h).symm)⟩

#print axioms vp_growing_tagged_restriction
end UltimateL.RouteCol

