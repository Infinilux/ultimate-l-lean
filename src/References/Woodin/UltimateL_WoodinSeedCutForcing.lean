import UltimateL_WoodinSmallForcingClosure
import UltimateL_CaptureProducts
import YesMetaZFC.Model.Forcing.Ground.LocalExtension

/-! # Actual generic inclusions for the bounded cut of a supercompact seed

The seed map is elementary, not a member-full embedding. Instead take the
collapse of its pointwise image on a single rank. Its whole range is a set
inside the target, so the common generic produces an actual full map of
the first extensions. This makes the ground closure and the intermediate
inclusion in the small-probe comparison provable for this cut.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.CaptureModel
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}
variable (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap M N)
variable {B R z : M.Domain} {H : N.Domain → Prop}
    (O : Cond_order_d M B R z) (gen : Generic_d N (e.map B) (e.map R) (e.map z) H)
local_alias "G" => H ∘ e.map
local_alias "L" => extension_l M Z B R z G
local_alias "E" => extension_l N W (e.map B) (e.map R) (e.map z) H
include O gen
/-- A full ground inclusion that enumerates an actual set of the
outer model lifts to a full inclusion for the same forcing and filter.
Neither external well-foundedness nor elementarity of the inclusion
itself is used. The lift identifies actual ground-name values. -/
theorem common_set_lift_of_set_range {X : N.Domain}
    (range : ∀ y, N.mem y X ↔ ∃ x, e.map x = y)
    (j : M.Domain → L.Domain) (gj : ∀ a, Gval_d M B R z G a (j a))
    (k : N.Domain → E.Domain) (gk : ∀ a, Gval_d N (e.map B) (e.map R) (e.map z) H a (k a)) :
    ∃ (i : FullMap L E) (Y : E.Domain), (∀ y, E.mem y Y ↔ ∃ d, i.map d = y) ∧
      (∀ a, i.map (j a) = k (e.map a)) ∧
      ∀ τ x, Qval_d M B R z G τ x → Qval_d N (e.map B) (e.map R) (e.map z) H (e.map τ) (i.map x) := by
  let I := kp_pair_l (ZF.modelsKP W)
  have tr : N.TransitiveSet X := by
    intro y xy v vy
    obtain ⟨a,rfl⟩ := (range y).mp xy
    obtain ⟨d,_,rfl⟩ := (e.full a v).mp vy
    exact (range _).mpr ⟨d,rfl⟩
  obtain ⟨a₀⟩ := M.nonempty
  obtain ⟨c,S,mdl,rel⟩ := smdl_membership_l I W (show ∃ y, N.mem y X from ⟨e.map a₀,(range _).mpr ⟨a₀,rfl⟩⟩)
  have src : Smem_d I c X S := ⟨mdl,rel⟩
  let A := smdl_structure_l I (R:=S) src.1.2.1
  let f : M.Domain → A.Domain := fun a => ⟨e.map a,(range _).mpr ⟨a,rfl⟩⟩
  have onto : Function.Surjective f := fun y =>
    let ⟨a,eq⟩ := (range y.val).mp y.property
    ⟨a,Subtype.ext eq⟩
  have mem (a d : M.Domain) : M.mem a d ↔ A.mem (f a) (f d) :=
    e.mem.symm.trans (smem_member_l I mdl rel (f a) (f d)).symm
  have el : Pe_d f := fun φ _ ρ => formula_image_l f onto mem φ ρ
  have ZA : A.Models ZF := by
    refine ⟨smem_ext_l I mdl rel tr W.1,fun φ hφ => ?_⟩
    rw [Structure.satisfiesSentence_iff]
    intro assignment
    let ρ : Env M 0 := ⟨Fin.elim0,fun _ => a₀⟩
    have truth := (formula_image_l f onto mem φ.formula ρ).mp
      ((Structure.satisfiesSentence_iff M φ).mp (Z.2 φ hφ) ρ.free)
    exact (Formula.closed_env_l _ φ.freeClosed (funext fun n => Fin.elim0 n)).mp truth
  let hA : A.Domain → Prop := H ∘ Subtype.val
  have inj : Function.Injective (Subtype.val : A.Domain → N.Domain) := fun _ _ eq => Subtype.ext eq
  have full := smem_full_l I src tr
  have gA : Generic_d A (f B) (f R) (f z) hA := gen.ground_pull_l (ZF.modelsKP ZA) W.1 Subtype.val inj full
  have g := gen.ground_pull_l (ZF.modelsKP Z) W.1 e.map e.inj e.full
  have ON := image_cond_order_l (ZF.modelsKP Z) W.1 e.map e.inj e.full O
  have OA := em_order_l Z.1 ZA.1 f el O
  obtain ⟨p,hp⟩ := g.inhabited
  obtain ⟨k₀,kc,kf,ki⟩ := check_map_l ON W gen hp
  have eqk : k₀ = k := funext fun a => (gval_check_map_l ON W gen hp k₀ kc a (k a)).mp (gk a)
  subst k₀
  obtain ⟨Y,_,h,_,hi,ran,hf,hv,_⟩ := local_ground_extension_l W src tr ZA OA gen k ki kf gk
  obtain ⟨l,li,le,lv,lo⟩ := em_lift_same_l Z ZA f el rfl rfl rfl O g gA (fun _ accepted => accepted)
  have ls := lo onto
  have lm (x y : L.Domain) : L.mem x y ↔ (extension_l A ZA (f B) (f R) (f z) hA).mem (l x) (l y) := by
    let ρ : Env L 2 := ⟨Fin.cases y (fun _ => x),fun _ => x⟩
    exact le (.mem (.bound 1) .newest) (by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed]) ρ
  let i : FullMap L E := ⟨h ∘ l,hi.comp li,fun y v => (hf (l y) v).trans ⟨
    fun ⟨w,wy,wv⟩ => by
      obtain ⟨x,rfl⟩ := ls w
      exact ⟨x,(lm x y).mpr wy,wv⟩,
    fun ⟨x,xy,xv⟩ => ⟨l x,(lm x y).mp xy,xv⟩⟩⟩
  have vals τ x (vx : Qval_d M B R z G τ x) :
      Qval_d N (e.map B) (e.map R) (e.map z) H (e.map τ) (i.map x) :=
    hv (f τ) _ (lv _ _ vx)
  have ran' (y : E.Domain) : E.mem y Y ↔ ∃ d, i.map d = y := (ran y).trans ⟨
    fun ⟨v,eq⟩ => by
      obtain ⟨d,rfl⟩ := ls v
      exact ⟨d,eq⟩,
    fun ⟨d,eq⟩ => ⟨l d,eq⟩⟩
  refine ⟨i,Y,ran',fun a => ?_,vals⟩
  obtain ⟨b,t,hb,check,val⟩ := gj a
  exact ((gk (e.map a)).unique_l ON W gen ⟨e.map b,e.map t,hb,
    image_check_l e.map e.inj e.full (ZF.modelsKP Z) W.1 check,vals _ _ val⟩).symm


/-- Forget the set bound when only the value-preserving lift is needed. -/
theorem common_lift_of_set_range {X : N.Domain}
    (range : ∀ y, N.mem y X ↔ ∃ x, e.map x = y)
    (j : M.Domain → L.Domain) (gj : ∀ a, Gval_d M B R z G a (j a))
    (k : N.Domain → E.Domain) (gk : ∀ a, Gval_d N (e.map B) (e.map R) (e.map z) H a (k a)) :
    ∃ i : FullMap L E, (∀ a, i.map (j a) = k (e.map a)) ∧
      ∀ τ x, Qval_d M B R z G τ x → Qval_d N (e.map B) (e.map R) (e.map z) H (e.map τ) (i.map x) := by
  obtain ⟨i,_,_,com,val⟩ := common_set_lift_of_set_range Z W e O gen range j gj k gk
  exact ⟨i,com,val⟩

omit O gen

include Z W in
/-- An actual generic supplied on the rank-cut side gives a generic in
the target on the very same conditions. An arbitrary outer dense set
is first intersected with the condition set and then read back. -/
theorem subsetCover_push_generic {P U v : M.Domain} {F : M.Domain → Prop}
    (closed : SubsetCover e P) (g : Generic_d M P U v F) :
    Generic_d N (e.map P) (e.map U) (e.map v) (Em_generic_d e.map F) ∧
      Em_generic_d e.map F ∘ e.map = F := by
  have edge := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP Z)) W.1
  have low a b : Below_d M P U v a b ↔ Below_d N (e.map P) (e.map U) (e.map v) (e.map a) (e.map b) :=
    and_congr e.mem.symm (and_congr (not_congr e.inj.eq_iff.symm) (edge a b U))
  refine ⟨⟨?_,?_,?_,?_,?_⟩,funext (fun a => propext ⟨?_,fun ha => ⟨a,ha,rfl⟩⟩)⟩
  · rintro _ ⟨a,ha,rfl⟩
    exact ⟨e.mem.mpr (g.proper _ ha).1,fun eq => (g.proper _ ha).2 (e.inj eq)⟩
  · obtain ⟨a,ha⟩ := g.inhabited
    exact ⟨e.map a,a,ha,rfl⟩
  · rintro _ q ⟨a,ha,rfl⟩ hq aq
    obtain ⟨b,hb,rfl⟩ := (e.full P q).mp hq
    exact ⟨b,g.upward _ _ ha hb ((edge a b U).mpr aq),rfl⟩
  · rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    obtain ⟨c,hc,ca,cb⟩ := g.directed a b ha hb
    exact ⟨e.map c,⟨c,hc,rfl⟩,(edge c a U).mp ca,(edge c b U).mp cb⟩
  · rintro _ ⟨a,ha,rfl⟩ D dense
    obtainₛ A,aa := ⟪q ∈ D | q ∈ ⌜(e.map P)⌝ₛ⟫
    obtain ⟨T,eq⟩ := closed A (fun q hx => ((aa q).mp hx).2)
    have dd : Dense_d M P U v (fun q => M.mem q T) a := by
      intro q hq
      obtain ⟨r,hr,rd⟩ := dense (e.map q) ((low q a).mp hq)
      obtain ⟨s,_,rfl⟩ := (e.full P r).mp hr.1
      exact ⟨s,(low s q).mpr hr,e.mem.mp (eq ▸ (aa _).mpr ⟨rd,hr.1⟩)⟩
    obtain ⟨q,hq,qt⟩ := g.meets a ha T dd
    exact ⟨e.map q,⟨q,hq,rfl⟩,((aa _).mp (eq ▸ e.mem.mpr qt)).1⟩
  · rintro ⟨b,hb,eq⟩
    exact e.inj eq ▸ hb

/-- All quantifiers after the choice of this ground inclusion are
actual common forcing arrangements. Both generic restrictions, the
intermediate full inclusion and the final inner real names are produced. -/
def TwoProbeCapture {M : Structure.{u}} {N : Structure.{v}}
    (C : M.Models ZFC) (W : N.Models ZF) (e : FullMap M N) : Prop :=
  let Z := ZFC.models_zf_l C
  let I := kp_pair_l (ZF.modelsKP Z)
  ∀ {ω μ ν B R z : M.Domain} (_hw : M.IsOmega ω) (_hm : M.IsInfiniteCardinal I ω μ)
      (_wμ : M.mem ω μ) (_νμ : M.mem ν μ) (_smB : M.CardinalLessOrEqual I B ν)
      (O : Cond_order_d M B R z) {H : N.Domain → Prop}
      (gen : Generic_d N (e.map B) (e.map R) (e.map z) H),
    let g := gen.ground_pull_l (ZF.modelsKP Z) W.1 e.map e.inj e.full
    let L := extension_l M Z B R z (H ∘ e.map)
    let E := extension_l N W (e.map B) (e.map R) (e.map z) H
    let ZL := preserves_zf_l O Z g
    let ON := image_cond_order_l (ZF.modelsKP Z) W.1 e.map e.inj e.full O
    let ZE := preserves_zf_l ON W gen
    ∃ (j : M.Domain → L.Domain) (k : N.Domain → E.Domain) (i : FullMap L E),
      (∀ a, Gval_d M B R z (H ∘ e.map) a (j a)) ∧
      (∀ a, Gval_d N (e.map B) (e.map R) (e.map z) H a (k a)) ∧
      (∀ a, i.map (j a) = k (e.map a)) ∧
      (∀ τ x, Qval_d M B R z (H ∘ e.map) τ x →
        Qval_d N (e.map B) (e.map R) (e.map z) H (e.map τ) (i.map x)) ∧
      (∀ {P U v : L.Domain} (F : L.Domain → Prop), L.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP ZL)) P (j μ) →
        Generic_d L P U v F → Generic_d E (i.map P) (i.map U) (i.map v) (Em_generic_d i.map F) ∧
          Em_generic_d i.map F ∘ i.map = F) ∧
      ∀ {P U v : L.Domain} (_OP : Cond_order_d L P U v)
        (_smP : L.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP ZL)) P (j μ))
        {K : E.Domain → Prop} (_probe : Generic_d E (i.map P) (i.map U) (i.map v) K),
        ∃ l : E.Domain → (extension_l E ZE (i.map P) (i.map U) (i.map v) K).Domain,
          (∀ a, Gval_d E (i.map P) (i.map U) (i.map v) K a (l a)) ∧
          Generic_d L P U v (K ∘ i.map) ∧ ∀ x, Fn0_d (l (i.map (j ω))) (l (i.map (j ω))) x →
            ∃ τ, Fn_value_d ZL (l ∘ i.map) P U v (j ω) τ (K ∘ i.map) x

/-- A set-presented full inclusion with closure on ground graphs supplies
the *entire* two-step comparison, not merely a check map conditional on
a first-extension inclusion. -/
theorem twoProbeCapture_of_set_range (C : M.Models ZFC) {X : N.Domain}
    (range : ∀ y, N.mem y X ↔ ∃ x, e.map x = y)
    (closed : ∀ a b f, Fn0_d (M:=N) (e.map a) (e.map b) f → ∃ f₀, e.map f₀ = f) :
    TwoProbeCapture C W e := by
  intro ω μ ν B R z hw hm wμ νμ smB O H gen g L E ZL ON ZE
  let Z := ZFC.models_zf_l C
  obtain ⟨b,hb⟩ := g.inhabited
  obtain ⟨j,jc,_,_⟩ := check_map_l O Z g hb
  obtain ⟨k,kc,_,_⟩ := check_map_l ON W gen hb
  have gj a := (gval_check_map_l O Z g hb j jc a (j a)).mpr rfl
  have gk a := (gval_check_map_l ON W gen hb k kc a (k a)).mpr rfl
  obtain ⟨i,comm,read⟩ := common_lift_of_set_range Z W e O gen range j gj k gk
  obtain ⟨q,hq⟩ := smB
  obtain ⟨r,hr⟩ := ZF.exists_inclusionInjection Z (kp_pair_l (ZF.modelsKP Z)) (hm.1.1.transitive.memberSubset νμ)
  have smallB := ZF.exists_compositionInjection Z (kp_pair_l (ZF.modelsKP Z)) hq hr
  obtain ⟨s,idm⟩ := Structure.Equinumerous.refl Z (kp_pair_l (ZF.modelsKP Z)) μ
  have cap := common_small_subsetCover Z W e O gen (subsetCover_of_sequence_closure Z W e hw (closed μ ω)) hw hm
    smallB ⟨s,idm.1⟩ j gj k gk i comm
  refine ⟨j,k,i,gj,gk,comm,read,fun F smP gg =>
    subsetCover_push_generic ZL ZE i (subsetCover_small ZL ZE i cap smP) gg,?_⟩
  intro P U v OP smP K probe
  have OK := image_cond_order_l (ZF.modelsKP ZL) ZE.1 i.map i.inj i.full OP
  obtain ⟨p,hp⟩ := probe.inhabited
  obtain ⟨l,lc,_,_⟩ := check_map_l OK ZE probe hp
  have gl a := (gval_check_map_l OK ZE probe hp l lc a (l a)).mpr rfl
  exact ⟨l,gl,common_two_small_real_pull Z W e O gen C hw hm wμ νμ ⟨q,hq⟩ (closed μ ω)
    j gj k gk i comm OP smP probe l gl⟩

section Seed
variable (C : M.Models ZFC)
local_alias "Z₀" => ZFC.models_zf_l C
local_alias "I₀" => kp_pair_l (ZF.modelsKP Z₀)
variable {θ T δ : M.Domain} (rank : V_d I₀ θ T) (nt : Nonempty {x // M.mem x T})
local_alias "D" => rt_model_l T nt

include rank in
/-- Fix the very same CutCopy as a label chart or a tree comparison;
no fresh ultrapower or independent collapse is chosen here. -/
theorem two_probe_of_cutCopy {N : Structure.{v}} (CN : N.Models ZFC)
    {j : M.Domain → N.Domain} {s X π σ : N.Domain} {c : M.Domain → N.Domain}
    (d : CutCopy M N T j s X π σ c) (lim : M.IsLimitOrdinal θ) (CD : D.Models ZFC) :
    ∃ e : FullMap D N, (∀ a : D.Domain, e.map a = c a.val) ∧ (∀ B : D.Domain, SubsetCover e B) ∧
      TwoProbeCapture CD (ZFC.models_zf_l CN) e := by
  let e : FullMap D N := ⟨fun a => c a.val,
    fun a b eq => Subtype.ext (d.inj a.property b.property eq),fun a y =>
      (d.at_mem a.property y).trans ⟨fun ⟨x,hx,eq⟩ =>
        ⟨⟨x,d.source _ a.property _ hx⟩,hx,eq⟩,fun ⟨x,hx,eq⟩ => ⟨x.val,hx,eq⟩⟩⟩
  have range (y : N.Domain) : N.mem y X ↔ ∃ a : D.Domain, e.map a = y :=
    (d.image y).trans ⟨fun ⟨a,ha,eq⟩ => ⟨⟨a,ha⟩,eq⟩,fun ⟨a,eq⟩ => ⟨a.val,a.property,eq⟩⟩
  refine ⟨e,fun _ => rfl,?_,twoProbeCapture_of_set_range (ZFC.models_zf_l CN) e CD range ?_⟩
  · intro a t sub
    obtain ⟨r,hr,eq⟩ := d.subset_copy Z₀ (ZFC.models_zf_l CN) rank a.property sub
    exact ⟨⟨r,hr⟩,eq⟩
  intro a b f fn
  obtain ⟨t,ht,eq⟩ := d.function_copy Z₀ (ZFC.models_zf_l CN) rank lim a.property b.property
    (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l CN)) fn)
  exact ⟨⟨t,ht⟩,eq⟩

include rank in
/-- Choose the actual ultrapower from supercompactness. On a single
limit rank with its native ZFC theory we construct the *collapsed
pointwise image*, not the usually larger elementary image j(T).
The comparison map sends a to the collapse of j(a); all checks and
successive small generic names use this explicitly bounded map. -/
theorem supercompact_rank_two_probe (sc : UltimateL.Intro.SupercompactAt I₀ δ)
    (lim : M.IsLimitOrdinal θ) (CD : D.Models ZFC) :
    ∃ (N : Structure.{u}) (CN : N.Models ZFC) (j : M.Domain → N.Domain) (s X π σ : N.Domain)
      (c : M.Domain → N.Domain) (e : FullMap D N),
      Seed C CN δ T j s ∧ CutCopy M N T j s X π σ c ∧
      (∀ a : D.Domain, e.map a = c a.val) ∧ (∀ B : D.Domain, SubsetCover e B) ∧ TwoProbeCapture CD (ZFC.models_zf_l CN) e := by
  obtain ⟨N,CN,j,s,seed⟩ := supercompact_seed C sc T
  obtain ⟨X,π,σ,c,d⟩ := seed.cut (v_transitive_l I₀ rank)
  obtain ⟨e,eq,closed,both⟩ := two_probe_of_cutCopy C rank nt CN d lim CD
  exact ⟨N,CN,j,s,X,π,σ,c,e,seed,d,eq,closed,both⟩

include rank in

/-- For an inaccessible cutoff even native ZFC on the ground rank is
derived. This statement chooses the target, the seed, and both generic
comparison maps; it makes no global fullness assertion about j. -/
theorem supercompact_inaccessible_two_probe (sc : UltimateL.Intro.SupercompactAt I₀ δ)
    {ω : M.Domain} (hw : M.IsOmega ω) (above : M.mem ω θ)
    (reg : M.IsRegularCardinal I₀ θ) (strong : M.IsStrongLimitCardinal I₀ θ) :
    ∃ (CD : D.Models ZFC) (N : Structure.{u}) (CN : N.Models ZFC) (j : M.Domain → N.Domain)
      (s X π σ : N.Domain) (c : M.Domain → N.Domain) (e : FullMap D N),
      Seed C CN δ T j s ∧ CutCopy M N T j s X π σ c ∧
      (∀ a : D.Domain, e.map a = c a.val) ∧ (∀ B : D.Domain, SubsetCover e B) ∧
      TwoProbeCapture CD (ZFC.models_zf_l CN) e := by
  obtain ⟨_,_,mem,mdl⟩ := zc_inaccessible_l C hw above reg strong rank
  have CD := mdl.membership_l I₀ Z₀ hw mem nt
  exact ⟨CD,supercompact_rank_two_probe C rank nt sc reg.isLimitOrdinal CD⟩
end Seed

end UltimateL.Intro.WeakCollapse
