import UltimateL_WoodinGHWoodinProductGlobal

/-! # The native product has the full ordinal height

The image of the constant ordinal a is *not* assumed to equal a. Rather
the internally definable, strictly increasing assignment a ↦ value(const a)
dominates the identity by ordinal minimality. Fullness of the native map
then shows that every ambient ordinal is in its transitive range. -/
namespace UltimateL.Intro.RankMarker.WoodinProduct.Hod
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal FilterZF
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {I U F P w : M.Domain}
variable (hw : M.IsOmega w) (dc : Dc_d J w) (params : Fn0_d I P F) (u : Maximal_d (ℳ:=M) I U) (cc : Cc_d w I U)
local_alias "H" => model Z u.1 F
local_alias "e" => fullMap Z hw dc params u cc
local_alias "W" => ZFC.models_zf_l (model_zfc Z params u)

set_predicate ConstantValue / constantValue_m (I U F a y) in M :=
  ⟪∃ f, NativeValue(I,U,F,f,y) ∧ ∀ i ∈ I, rd_entry0_sat_l(i,a,f)⟫

theorem constant_value_iff {a y : M.Domain} :
    ConstantValue I U F a y ↔ ∃ f : Section I F, (∀ i : Index I, val f i = a) ∧ e.map (germ u.1 f) = y := by
  constructor
  · rintro ⟨f,v,all⟩
    obtain ⟨X,A,R,z,xt,empty,zx,ss,fa,fv⟩ := v
    let s := stage_formula.mp ss
    let f' := repSection s fa
    have vv : NativeValue I U F f'.graph y := ⟨X,A,R,z,xt,empty,zx,ss,fa,fv⟩
    exact ⟨f',fun i => value_eq Z f' (all i.val i.property),
      (native_value_equal Z hw dc params u cc (collapse_spec Z hw dc params u cc f') vv).mpr
        ((raw_eq Z u.1 f' f').mpr ⟨I,u.1.2.1,fun _ _ => rfl⟩)⟩
  · rintro ⟨f,h,rfl⟩
    exact ⟨f.graph,collapse_spec Z hw dc params u cc f,fun i hi =>
      (h ⟨i,hi⟩) ▸ val_entry f ⟨i,hi⟩⟩

include Z hw dc params u cc in
theorem constant_value_exists {a : M.Domain} (oa : M.IsOrdinal a) : ∃ y, ConstantValue I U F a y := by
  obtain ⟨s,h⟩ := constant_ordinal (I:=I) (F:=F) Z oa
  exact ⟨_,(constant_value_iff Z hw dc params u cc).mpr ⟨s,h,rfl⟩⟩

include Z hw dc params u cc in
theorem constant_value_ordinal {a y : M.Domain} (oa : M.IsOrdinal a) (v : ConstantValue I U F a y) : M.IsOrdinal y := by
  obtain ⟨f,rows,rfl⟩ := (constant_value_iff Z hw dc params u cc).mp v
  apply (KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full).mp
  let φ : Formula 1 1 := Formula.isOrdinal .newest
  let t : Fin 1 → Section I F := fun _ => f
  apply (Formula.satisfies_isOrdinal_iff (productEnv Z u.1 t f) .newest).mp
  apply (los Z params u φ (Formula.isOrdinal_freeClosed .newest rfl) t f).mpr
  refine ⟨I,u.1.2.1,fun i _ => (Formula.satisfies_isOrdinal_iff (localEnv Z params i t f) .newest).mpr ?_⟩
  let m := hb_model_l Z (param params i)
  let j : m.Domain → M.Domain := Subtype.val
  have full a y : M.mem y (j a) ↔ ∃ b, m.mem b a ∧ j b=y :=
    ⟨fun h => ⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,fun ⟨_,h,eq⟩ => eq ▸ h⟩
  exact (KP.kp_ord_image_l (ZF.modelsKP (hb_model_zf_l Z (param params i))) K j
    (fun _ _ h => Subtype.ext h) full (a:=atRow Z params i f)).mpr (by
      change M.IsOrdinal (val f i)
      rw [rows i]; exact oa)

include Z hw dc params u cc in
theorem constant_value_mem {a b x y : M.Domain} (ab : M.mem a b)
    (v : ConstantValue I U F a x) (t : ConstantValue I U F b y) : M.mem x y := by
  obtain ⟨f,ra,rfl⟩ := (constant_value_iff Z hw dc params u cc).mp v
  obtain ⟨g,rb,rfl⟩ := (constant_value_iff Z hw dc params u cc).mp t
  exact e.mem.mpr ((read_mem Z u.1 f g).mpr ⟨I,u.1.2.1,fun i _ => by
    change M.mem (val f i) (val g i)
    rw [ra i,rb i]; exact ab⟩)

include Z hw dc params u cc in
theorem constant_value_dominates {a y : M.Domain} (oa : M.IsOrdinal a)
    (v : ConstantValue I U F a y) : M.MemberSubset a y := by
  apply Classical.byContradiction
  intro no
  obtain ⟨s,os,succ⟩ := KP.ordinal_successor_l K oa
  obtainₛ B,bad := ⟪b ∈ s | ∃ t, ConstantValue(I,U,F,b,t) ∧ ¬ b ⊆ t⟫
  have ab : M.mem a B := (bad a).mpr ⟨(succ a).mpr (.inr (fun _ => Iff.rfl)),y,v,no⟩
  obtain ⟨b,bb,least⟩ := os.least_eq_l Z.1 (fun x hx => ((bad x).mp hx).1) ⟨a,ab⟩
  obtain ⟨bs,t,bt,fail⟩ := (bad b).mp bb
  have ob := os.mem bs
  have ot := constant_value_ordinal Z hw dc params u cc ob bt
  apply fail
  intro d db
  have od := ob.mem db
  obtain ⟨q,dq⟩ := constant_value_exists (F:=F) Z hw dc params u cc od
  have dqsub : M.MemberSubset d q := by
    apply Classical.byContradiction
    intro n
    have dB := (bad d).mpr ⟨os.transitive b bs d db,q,dq,n⟩
    rcases least d dB with eq|bd
    · exact KP.mem_irrefl_d K d (eq ▸ db)
    · exact KP.mem_irrefl_d K d (od.transitive b bd d db)
  exact KP.ordinal_mem_transitive_of_subset_l K od (constant_value_ordinal Z hw dc params u cc od dq) dqsub
    ot.transitive (constant_value_mem Z hw dc params u cc db dq bt)

theorem full_ordinals (a : M.Domain) (oa : M.IsOrdinal a) :
    ∃ q : H.Domain, H.IsOrdinal q ∧ e.map q = a := by
  obtain ⟨y,cv⟩ := constant_value_exists (F:=F) Z hw dc params u cc oa
  have oy := constant_value_ordinal Z hw dc params u cc oa cv
  have sub := constant_value_dominates Z hw dc params u cc oa cv
  obtain ⟨f,_,rfl⟩ := (constant_value_iff Z hw dc params u cc).mp cv
  rcases KP.ordinal_trichotomy_l K oa oy with eq|lt|gt
  · exact ⟨_,(KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full).mpr oy,eq.symm⟩
  · obtain ⟨q,_,eq⟩ := (e.full _ a).mp lt
    exact ⟨q,(KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full).mpr (eq.symm ▸ oa),eq⟩
  · exact (KP.mem_irrefl_d K _ (sub _ gt)).elim

#print axioms constant_value_dominates
#print axioms full_ordinals
end UltimateL.Intro.RankMarker.WoodinProduct.Hod
