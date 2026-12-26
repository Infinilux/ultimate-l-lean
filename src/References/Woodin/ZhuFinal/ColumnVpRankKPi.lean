import ColumnVpRankSeparation
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

include Z in
/-- The rank union has actual KP and full Separation/Collection.
The remaining membership induction is carried out inside a genuine
transitive enclosure of a counterexample, not by host well-foundedness. -/
theorem vp_rank_model_kpi {D w : M.Domain}
    (tr : M.TransitiveSet D) (cl : Rd_closed_d D)
    (enc : ∀x,M.mem x D→∃U,M.mem U D∧M.TransitiveSet U∧M.mem x U)
    (ne : Nonempty {x // M.mem x D}) (hw : M.IsOmega w) (wd : M.mem w D)
    (sep : Sep_schema_d (rt_model_l D ne))
    (coll : ∀{n} (φ : BinarySchema n) (ρ : Env (rt_model_l D ne) n)
      (A : (rt_model_l D ne).Domain),
      (∀ x,(rt_model_l D ne).mem x A→∃ y,φ.denote ρ x y)→
      ∃Y : (rt_model_l D ne).Domain,∀x,(rt_model_l D ne).mem x A→
        ∃y,(rt_model_l D ne).mem y Y∧φ.denote ρ x y) :
    (rt_model_l D ne).Models KPi := by
  let N := rt_model_l D ne
  have hE := rt_model_ext_l Z.1 tr ne
  have same (x y : N.Domain) : (∀ z,N.mem z x↔N.mem z y)↔x.val=y.val := by
    change (∀z : N.Domain, M.mem z.val x.val↔M.mem z.val y.val)↔x.val=y.val
    exact ⟨fun h=>congrArg Subtype.val (hE.eq_of_same_members x y h),fun h=>h ▸ (fun _=>Iff.rfl)⟩
  have kp : N.Models KP := by
    refine ⟨hE,fun s hs=>?_⟩
    rw [Structure.satisfiesSentence_iff]
    intro f
    cases hs with
    | extensionality =>
      simp only [Axioms.extensionality,Sentence.ofFormula,Formula.satisfies_forall_iff,
        Formula.satisfies_imp_iff,Formula.satisfies_iff_iff,Formula.satisfies_mem_iff,Formula.satisfies_extensionalEq_iff_eq hE]
      exact hE.eq_of_same_members
    | emptySet =>
      obtain ⟨e,he,ew⟩ := hw.1.1
      exact (Axioms.satisfies_emptySet_iff f).mpr ⟨⟨e,tr w wd e ew⟩,fun z=>he z.val⟩
    | pairing =>
      apply (Axioms.satisfies_pairing_iff f).mpr
      intro x y
      obtain ⟨p,hp⟩ := KP.exists_pair K x.val y.val
      exact ⟨⟨p,cl .pair x.val y.val y.val x.property y.property y.property p hp⟩,
        fun z=>(hp z.val).trans (or_congr (same z x).symm (same z y).symm)⟩
    | union =>
      apply (Axioms.satisfies_union_iff f).mpr
      intro x
      obtain ⟨y,hy⟩ := KP.exists_union K x.val
      exact ⟨⟨y,cl .union x.val x.val x.val x.property x.property x.property y hy⟩,fun z=>(hy z.val).trans
        ⟨fun ⟨a,ha,hz⟩=>⟨⟨a,tr x.val x.property a ha⟩,ha,hz⟩,fun ⟨a,ha,hz⟩=>⟨a.val,ha,hz⟩⟩⟩
    | foundation =>
      apply (Axioms.foundation_sat_iff_d f).mpr
      intro x hx
      obtain ⟨z,hz⟩ := hx
      obtain ⟨a,ha,hm⟩ := KP.mem_minimal_exists_d K ⟨z.val,hz⟩
      exact ⟨⟨a,tr x.val x.property a ha⟩,ha,fun z hz=>hm z.val hz⟩
    | infinity =>
      apply (Axioms.satisfies_infinity_iff f).mpr
      refine ⟨⟨w,wd⟩,?_,fun x hx=>?_⟩
      · obtain ⟨e,he,ew⟩ := hw.1.1
        exact ⟨⟨e,tr w wd e ew⟩,fun z=>he z.val,ew⟩
      · obtain ⟨s,hs,sw⟩ := hw.1.2 x.val hx
        refine ⟨⟨s,tr w wd s sw⟩,fun z=>(hs z.val).trans (or_congr_right ?_),sw⟩
        exact ⟨fun h v=>h v.val,fun h=>(same z x).mp h ▸ (fun _=>Iff.rfl)⟩
    | separation φ =>
      apply (Formula.satisfies_forallClosure_iff f (Axioms.Schema.separationCore φ.toUnarySchema)).mpr
      intro b
      exact (Axioms.Schema.separation_sat_iff_d ⟨b,f⟩ φ.toUnarySchema).mpr (sep φ.toUnarySchema ⟨b,f⟩)
    | collection φ =>
      apply (Formula.satisfies_forallClosure_iff f (Axioms.Schema.collectionCore φ.toBinarySchema)).mpr
      intro b
      exact (Axioms.Schema.collection_sat_iff_d ⟨b,f⟩ φ.toBinarySchema).mpr (coll φ.toBinarySchema ⟨b,f⟩)
  apply KPi.models_iff_l.mpr
  refine ⟨kp,?_⟩
  intro n φ ρ progress x
  apply Classical.byContradiction
  intro bad
  obtain ⟨U,ud,ut,xu⟩ := enc x.val x.property
  let U' : N.Domain := ⟨U,ud⟩
  obtain ⟨A,ar⟩ := sep φ.neg ρ U'
  have af y : N.mem y A↔N.mem y U'∧¬φ.denote ρ y :=
    (ar y).trans (and_congr_right fun _=>UnarySchema.denote_neg φ ρ y)
  obtain ⟨a,aa,least⟩ := KP.mem_minimal_exists_d kp ⟨x,(af x).mpr ⟨xu,bad⟩⟩
  have au := ((af a).mp aa).1
  apply ((af a).mp aa).2
  apply progress a
  intro b ba
  apply Classical.byContradiction
  intro bbad
  exact least b ((af b).mpr ⟨ut a.val au b.val ba,bbad⟩) ba

#print axioms vp_rank_model_kpi
end UltimateL.RouteCol

