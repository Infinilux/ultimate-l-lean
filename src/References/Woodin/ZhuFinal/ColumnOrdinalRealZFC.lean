import ColumnRealHCZF
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro
open UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem ordinal_real_seed_wellorder {w S x U : M.Domain} (hw : M.IsOmega w)
    (ord : ∀ a,M.mem a S → M.IsOrdinal a) (xf : Fn0_d w w x)
    (seed : Seed (M:=M) S x U) :
    ∃ η,M.IsOrdinal η ∧ M.CardinalLessOrEqual J U η := by
  obtain ⟨p,pa,tc⟩ := seed
  obtain ⟨T,h,tr,xt,fn,inj⟩ := actual_real_hc_zf Z hw xf
  have ct : M.CardinalLessOrEqual J T w := ⟨h,fn0_function_l K fn,fun a b i ai bi=>
    inj a (fn.bound_l ai).1 b (fn.bound_l bi).1 i (fn.bound_l ai).2 ai bi⟩
  obtain ⟨W,wr⟩ := KP.exists_singleton K w
  obtain ⟨B,br⟩ := KP.exists_pair K S W
  obtain ⟨α,oa,bound⟩ := KPi.ordinal_bound_l (ZF.models_kpi_l Z) B
  have wa := bound W ((br W).mpr (.inr rfl)) w ((wr w).mpr rfl) (hw.isOrdinal K)
  have sα : M.MemberSubset S α := fun a aS=>bound S ((br S).mpr (.inl rfl)) a aS (ord a aS)
  obtain ⟨η,card,ae⟩ := ZF.exists_cardinalAbove Z J oa
  have we := card.1.transitive α ae w wa
  have wc : M.CardinalLessOrEqual J w η := ZF.exists_inclusionInjection Z J (card.1.transitive w we)
  have ic : M.IsInfiniteCardinal J w η := ⟨card,wc⟩
  obtain ⟨Y,yr⟩ := KP.exists_unionOfTwo K T η
  obtain ⟨V,vr⟩ := KP.exists_insert K Y S
  obtain ⟨C,cr⟩ := KP.exists_insert K V p
  have sub : M.MemberSubset S η := fun a aS=>card.1.transitive α ae a (sα a aS)
  have ytr : M.TransitiveSet Y := fun a ay b ba=>(yr b).mpr (((yr a).mp ay).elim
    (fun aT=>.inl (tr a aT b ba)) (fun aη=>.inr (card.1.transitive a aη b ba)))
  have vtr : M.TransitiveSet V := fun a av b ba=>(vr b).mpr (.inl (((vr a).mp av).elim
    (fun ay=>ytr a ay b ba) (fun eq=>(yr b).mpr (.inr (sub b (eq ▸ ba))))))
  have ctr : M.TransitiveSet C := by
    intro a ac b ba
    refine (cr b).mpr (.inl ?_)
    rcases (cr a).mp ac with av|rfl
    · exact vtr a av b ba
    · exact ((pa b).mp ba).elim (fun eq=>(vr b).mpr (.inr eq)) (fun eq=>(vr b).mpr (.inl ((yr b).mpr (.inl (eq.symm ▸ xt)))))
  have uC := tc.2.2 C ctr ((cr p).mpr (.inr rfl))
  obtain ⟨g,gi⟩ := ct
  obtain ⟨k,ki⟩ := wc
  have tcη := ZF.exists_compositionInjection Z J gi ki
  have yc := ZF.infinite_union_two_l J Z hw ic tcη (ZF.exists_inclusionInjection Z J (fun _ h=>h)) yr
  have cc := ZF.infinite_insert_l J Z hw ic (ZF.infinite_insert_l J Z hw ic yc vr) cr
  obtain ⟨e,ei⟩ := cc
  obtain ⟨d,di⟩ := ZF.exists_inclusionInjection Z J uC
  exact ⟨η,card.1,ZF.exists_compositionInjection Z J di ei⟩

include Z in
theorem ordinal_real_relative_zfc {w S x U : M.Domain} (hw : M.IsOmega w)
    (ord : ∀ a,M.mem a S → M.IsOrdinal a) (xf : Fn0_d w w x)
    (seed : Seed (M:=M) S x U) : (relativeModel Z U).Models ZFC := by
  let W := relativeModel Z U
  let T := la_model_zf_l U Z seed.transitive
  let I := kp_pair_l (ZF.modelsKP T)
  let e := la_inner_l Z seed.transitive
  let s : W.Domain := ⟨S,seed.contains_left Z⟩
  let y : W.Domain := ⟨x,seed.contains_right Z⟩
  let u : W.Domain := ⟨U,la_seed_l U (ZF.models_kpi_l Z)⟩
  let w' : W.Domain := ⟨w,la_ordinal_l U (ZF.models_kpi_l Z) seed.transitive (hw.isOrdinal K)⟩
  have hw' := la_omega_l U Z seed.transitive hw
  have so : ∀ a,W.mem a s → W.IsOrdinal a := fun a as=>
    (image_ordinal_kp_iff_l Subtype.val (fun _ _ h=>Subtype.ext h) e.full (ZF.modelsKP T) K).mpr (ord a.val as)
  have yf : Fn0_d w' w' y := (rq_fn_image_l T Z Subtype.val (fun _ _ h=>Subtype.ext h) e.full w' w' y).mpr xf
  obtain ⟨B,bs⟩ := seed_exists T s y
  have eq : B=u := Subtype.ext ((bs.image Z T e).unique Z seed)
  subst B
  obtain ⟨η,oη,f,fi⟩ := ordinal_real_seed_wellorder T hw' so yf bs
  have choice := la_wellordered_seed_choice_l T bs.transitive oη fi (la_model_all_l Z seed.transitive)
  exact ⟨T.1,fun a aa=>by cases aa with
    | zf h => exact T.2 a h
    | choice => exact choice⟩
#print axioms ordinal_real_relative_zfc
end UltimateL.RouteCol
