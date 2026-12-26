import UltimateL_RelativeTrace
import YesMetaZFC.Model.Forcing.Ground.RankRealNames
import YesMetaZFC.Model.Forcing.Functions.Generic
import YesMetaZFC.SetTheory.Card.InfiniteBound
import YesMetaZFC.Model.Forcing.Proper.Hereditary.Cardinal

/-! # Ground closure and checked subset names for common small forcing

This is the name-coverage part of the supercompact comparison for
Woodin 4.9(2). The map below is the **inclusion** of the inner model,
not the supercompact elementary embedding. Only agreement on ground
subsets of one index set is used; no conclusion about extension reals
is taken as a hypothesis. Compare Krueger, *Strong Compactness and
Stationary Sets*, Lemma 3.3: this file proves only the common *small*
forcing case needed for the real-name argument, not arbitrary
chain-condition preservation of all ordinal sequences. It does not
construct the supercompact target or the complementing trees. -/

namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}
variable (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap M N)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- Agreement on all ground subsets of the given index. -/
def SubsetCover (e : FullMap M N) (μ : M.Domain) : Prop :=
  ∀ t, N.MemberSubset t (e.map μ) → ∃ s, e.map s = t

include W in
/-- Use an actual internal injection to code the membership bits in μ. -/
theorem subsetCover_small {μ A : M.Domain} (closed : SubsetCover e μ)
    (small : M.CardinalLessOrEqual I A μ) : SubsetCover e A := by
  obtain ⟨f,ff⟩ := small
  let h := e.map f
  have edge := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP Z)) W.1
  intro t sub
  obtainₛ T,ht := ⟪i ∈ (e.map μ) | ∃ x ∈ t, entry_sat_l(x,i,h)⟫
  obtain ⟨s,hs⟩ := closed T (fun i hi => ((ht i).mp hi).1)
  obtainₛ a,ha := ⟪x ∈ A | ∃ i ∈ s, entry_sat_l(x,i,f)⟫
  refine ⟨a,W.1.eq_of_same_members _ _ (fun y => ⟨?_,?_⟩)⟩
  · intro ey
    obtain ⟨x,hx,rfl⟩ := (e.full a y).mp ey
    obtain ⟨_,i,si,xi⟩ := (ha x).mp hx
    obtain ⟨_,y,yt,yi⟩ := (ht (e.map i)).mp (hs ▸ e.mem.mpr si)
    obtain ⟨v,_,rfl⟩ := (e.full A y).mp (sub y yt)
    exact ff.2 x v i xi ((edge v i f).mpr yi) ▸ yt
  · intro yt
    obtain ⟨x,hx,rfl⟩ := (e.full A y).mp (sub y yt)
    obtain ⟨i,hi,xi⟩ := ff.1.2.2 x hx
    have it := (ht (e.map i)).mpr ⟨e.mem.mpr hi,e.map x,yt,(edge x i f).mp xi⟩
    exact e.mem.mpr ((ha x).mpr ⟨hx,i,e.mem.mp (hs ▸ it),xi⟩)

/-- The possible checked subnames have at most the size of their data.
This is an internal injection, not an external map of the carriers. -/
private theorem check_image_small {b D S : M.Domain}
    (cells : ∀ t, M.mem t S ↔ ∃ d, M.mem d D ∧ Check_d M b d t) :
    M.CardinalLessOrEqual I S D := by
  let ρ : Env M 1 := ⟨fun _ => b,fun _ => b⟩
  let φ : BinarySchema 1 := {code := closedₛ check_m (.bound 2) .newest (.bound 1)}
  have law t d : φ.denote ρ t d ↔ Check_d M b d t := readₛ check_sat_l M Z.1 _ _ _ _
  apply ZF.exists_setInjectionFromTo_of_denote Z I φ ρ
  · intro t ht
    obtain ⟨d,_,ct⟩ := (cells t).mp ht
    exact ⟨d,(law t d).mpr ct⟩
  · intro t _ d a hd ha
    exact check_injective_l M Z.1 (check_ind_l M Z) (KP.exists_pair (ZF.modelsKP Z))
      b d a t ((law t d).mp hd) ((law t a).mp ha)
  · intro t d ht hd
    obtain ⟨a,ha,ca⟩ := (cells t).mp ht
    exact check_injective_l M Z.1 (check_ind_l M Z) (KP.exists_pair (ZF.modelsKP Z))
      b a d t ca ((law t d).mp hd) ▸ ha
  · intro t s d _ _ ct cs
    exact check_unique_l M Z.1 (check_ind_l M Z) b d t s ((law t d).mp ct) ((law s d).mp cs)

include W in
/-- When both the data set and the actual forcing have size at most μ,
every outer normalized subset name has an inner name with *equal code*.
The condition b is the actual base used by the checks. -/
theorem pull_small_checked_name {μ ω B b D : M.Domain}
    (closed : SubsetCover e μ) (hw : M.IsOmega ω) (hm : M.IsInfiniteCardinal I ω μ)
    (smB : M.CardinalLessOrEqual I B μ) (smD : M.CardinalLessOrEqual I D μ)
    (hb : M.mem b B) {t : N.Domain}
    (bound : Ck_bound_d (e.map B) (e.map b) (e.map D) t) :
    ∃ s, Ck_bound_d B b D s ∧ e.map s = t := by
  obtain ⟨S,cells,_⟩ := check_image_l Z hb D
  obtainₛ A,prod := ⟪S × B⟫ using I
  obtain ⟨f,ff⟩ := check_image_small Z cells
  obtain ⟨g,gg⟩ := smD
  have smS := ZF.exists_compositionInjection Z I ff gg
  have smA := ZF.infinite_product_l I Z hw hm smS smB prod
  have prod' := image_product_l (hEN:=W.1) (hPN:=KP.exists_pair (ZF.modelsKP W))
    e.map e.inj e.full prod
  have sub : N.MemberSubset t (e.map A) := by
    intro v hv
    obtain ⟨s,p,d,sp,hp,hd,cs⟩ := bound v hv
    obtain ⟨a,ha,rfl⟩ := (e.full D d).mp hd
    obtain ⟨s₀,c₀⟩ := check_exists_l M Z.1 (check_ind_l M Z) (check_ops_l M Z) b a
    have eq := check_unique_l N W.1 (check_ind_l N W) (e.map b) (e.map a) (e.map s₀) s
      (image_check_l e.map e.inj e.full (ZF.modelsKP Z) W.1 c₀) cs
    exact (prod' v).mpr ⟨s,eq ▸ e.mem.mpr ((cells _).mpr ⟨a,ha,c₀⟩),p,hp,sp⟩
  obtain ⟨s,rfl⟩ := subsetCover_small Z W e closed smA t sub
  exact ⟨s,(image_ck_bound_l Z W e.map e.inj e.full).mpr bound,rfl⟩

include Z W in
/-- Internal μ-sequence closure implies the weaker subset agreement used
by the forcing proof. Only sequences of naturals are needed: decode the
characteristic function, using different zero and one values. -/
theorem subsetCover_of_sequence_closure {μ ω : M.Domain} (hw : M.IsOmega ω)
    (cl : ∀ f, Fn0_d (M:=N) (e.map μ) (e.map ω) f → ∃ f₀, e.map f₀ = f) :
    SubsetCover e μ := by
  obtain ⟨zero,empty,hz⟩ := hw.1.1
  obtain ⟨one,succ,ho⟩ := hw.1.2 zero hz
  have ne : zero ≠ one := fun eq => empty zero (eq ▸ succ.predecessor_mem)
  let a := e.map zero
  let b := e.map one
  have ab : a ≠ b := fun eq => ne (e.inj eq)
  intro t sub
  obtainₛ F, fn, law := ⟪x ∈ (e.map μ) ↦ d ∈ (e.map ω) |
    (x ∈ t ∧ d = b) ∨ (¬ x ∈ t ∧ d = a)⟫ using (kp_pair_l (ZF.modelsKP W))
  case total =>
    intro x _
    by_cases hx : N.mem x t
    · exact ⟨b,Or.inl ⟨hx,rfl⟩⟩
    · exact ⟨a,Or.inr ⟨hx,rfl⟩⟩
  case unique =>
    intro x _ d d' hd hd'
    rcases hd with ⟨hx,rfl⟩ | ⟨hx,rfl⟩ <;> rcases hd' with ⟨hx',rfl⟩ | ⟨hx',rfl⟩
    · rfl
    · exact (hx' hx).elim
    · exact (hx hx').elim
    · rfl
  case bound =>
    intro x d _ h
    rcases h with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact e.mem.mpr ho
    · exact e.mem.mpr hz
  obtain ⟨f,eq⟩ := cl F (fn0_of_function_l (ZF.modelsKP W) fn)
  have edge := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP Z)) W.1
  obtainₛ s,ss := ⟪x ∈ μ | entry_sat_l(x,one,f)⟫
  refine ⟨s,W.1.eq_of_same_members _ _ (fun y => ⟨?_,?_⟩)⟩
  · intro hy
    obtain ⟨x,hx,rfl⟩ := (e.full s y).mp hy
    have xf := (edge x one f).mp ((ss x).mp hx).2
    rcases ((law _ b).mp (eq ▸ xf)).2 with yes | no
    · exact yes.1
    · exact (ab no.2.symm).elim
  · intro hy
    obtain ⟨x,hx,rfl⟩ := (e.full μ y).mp (sub y hy)
    have xb := (law (e.map x) b).mpr ⟨e.mem.mpr hx,Or.inl ⟨hy,rfl⟩⟩
    exact e.mem.mpr ((ss x).mpr ⟨hx,(edge x one f).mpr (eq ▸ xb)⟩)

section CommonExtension
variable {μ ω B R z D : M.Domain} {H : N.Domain → Prop}
    (O : Cond_order_d M B R z) (gen : Generic_d N (e.map B) (e.map R) (e.map z) H)
local_alias "G" => H ∘ e.map
local_alias "L" => extension_l M Z B R z G
local_alias "E" => extension_l N W (e.map B) (e.map R) (e.map z) H

include O gen

/-- A name for the actual outer extension subset, not just a statement
about the outer name pool. The chosen base condition is in the filter. -/
theorem common_small_subset_name (closed : SubsetCover e μ) (hw : M.IsOmega ω)
    (hm : M.IsInfiniteCardinal I ω μ) (smB : M.CardinalLessOrEqual I B μ)
    (smD : M.CardinalLessOrEqual I D μ)
    (k : N.Domain → E.Domain)
    (ground : ∀ a, Gval_d N (e.map B) (e.map R) (e.map z) H a (k a))
    {b : M.Domain} (hb : H (e.map b)) {x : E.Domain} (sub : E.MemberSubset x (k (e.map D))) :
    ∃ τ, Ck_bound_d B b D τ ∧ Qval_d N (e.map B) (e.map R) (e.map z) H (e.map τ) x := by
  have ON := image_cond_order_l (ZF.modelsKP Z) W.1 e.map e.inj e.full O
  have bn := (gen.proper _ hb).1
  have bm := e.mem.mp bn
  obtain ⟨pool,law⟩ := ck_pool_exists_l W bn (e.map D)
  obtain ⟨a,ca,_,_⟩ := zf_check_l N W bn (e.map D)
  obtain ⟨l,checks,_,_⟩ := check_map_l ON W gen hb
  have eq : l = k := funext fun d => (gval_check_map_l ON W gen hb l checks d (k d)).mp (ground d)
  subst l
  obtain ⟨σ,hσ,val⟩ := law.represent_l W ON bn ca gen (checks (e.map D) a ca) sub
  obtain ⟨τ,hτ,rfl⟩ := pull_small_checked_name Z W e closed hw hm smB smD bm ((law σ).mp hσ)
  exact ⟨τ,hτ,val⟩

/-- Every actual outer real after common small forcing has a name and a
real value in the inner extension, with its full function graph read
in the outer extension. No embedding of the extensions is needed. -/
theorem common_small_real_pull (closed : SubsetCover e μ) (hw : M.IsOmega ω)
    (hm : M.IsInfiniteCardinal I ω μ) (smB : M.CardinalLessOrEqual I B μ)
    (k : N.Domain → E.Domain)
    (ground : ∀ a, Gval_d N (e.map B) (e.map R) (e.map z) H a (k a)) :
    Generic_d M B R z G ∧ ∀ x, Fn0_d (k (e.map ω)) (k (e.map ω)) x →
      ∃ τ, Fn_value_d Z (k ∘ e.map) B R z ω τ G x := by
  have g := gen.ground_pull_l (ZF.modelsKP Z) W.1 e.map e.inj e.full
  have ON := image_cond_order_l (ZF.modelsKP Z) W.1 e.map e.inj e.full O
  have ZE := preserves_zf_l ON W gen
  obtain ⟨b,hb⟩ := g.inhabited
  obtain ⟨l,lc,lf,li⟩ := check_map_l ON W gen hb
  have eq : l = k := funext fun d => (gval_check_map_l ON W gen hb l lc d (k d)).mp (ground d)
  subst l
  obtainₛ D,prod := ⟪ω × ω⟫ using I
  have smD := ZF.infinite_product_l I Z hw hm hm.2 hm.2 prod
  have pN := image_product_l (hEN:=W.1) (hPN:=KP.exists_pair (ZF.modelsKP W)) e.map e.inj e.full prod
  have pE := image_product_l (hEN:=ZE.1) (hPN:=KP.exists_pair (ZF.modelsKP ZE)) k li lf pN
  refine ⟨g,fun x real => ?_⟩
  have sub : E.MemberSubset x (k (e.map D)) := fun v hv => (pE v).mpr (real.1 v hv)
  obtain ⟨τ,bound,val⟩ := common_small_subset_name Z W e O gen closed hw hm smB smD k ground hb sub
  exact ⟨τ,bound.real_pull_l Z W e.map e.inj e.full prod O g gen (fun _ => Iff.rfl) hb k ground val real⟩

/-- In any common presentation compatible with ground checks, actual
μ-subsets are captured after one small forcing.  This is the closure
needed to apply the name argument a second time to a probe. -/
theorem common_small_subsetCover (closed : SubsetCover e μ) (hw : M.IsOmega ω)
    (hm : M.IsInfiniteCardinal I ω μ) (smB : M.CardinalLessOrEqual I B μ)
    (smD : M.CardinalLessOrEqual I D μ)
    (j : M.Domain → L.Domain) (gj : ∀ a, Gval_d M B R z G a (j a))
    (k : N.Domain → E.Domain) (gk : ∀ a, Gval_d N (e.map B) (e.map R) (e.map z) H a (k a))
    (i : FullMap L E) (comm : ∀ a, i.map (j a) = k (e.map a)) : SubsetCover i (j D) := by
  have g := gen.ground_pull_l (ZF.modelsKP Z) W.1 e.map e.inj e.full
  have ON := image_cond_order_l (ZF.modelsKP Z) W.1 e.map e.inj e.full O
  have ZE := preserves_zf_l ON W gen
  obtain ⟨b,hb⟩ := g.inhabited
  obtain ⟨k₀,kc,kf,ki⟩ := check_map_l ON W gen hb
  have eqk : k₀ = k := funext fun d => (gval_check_map_l ON W gen hb k₀ kc d (k d)).mp (gk d)
  subst k₀
  obtain ⟨j₀,jc,_,ji⟩ := check_map_l O Z g hb
  have eqj : j₀ = j := funext fun d => (gval_check_map_l O Z g hb j₀ jc d (j d)).mp (gj d)
  subst j₀
  intro x sub
  have sub' : E.MemberSubset x (k (e.map D)) := comm D ▸ sub
  obtain ⟨τ,bound,val⟩ := common_small_subset_name Z W e O gen closed hw hm smB smD k gk hb sub'
  obtain ⟨y,vy⟩ := name_value_l (R:=R) (z:=z) (U:=G) (bound.name_l Z (g.proper b hb).1)
  obtain ⟨cover,read⟩ := bound.value_image_l Z W e.map e.inj e.full O g gen (fun _ => Iff.rfl)
    j k jc kc vy val ji ki
  refine ⟨y,ZE.1.eq_of_same_members _ _ (fun v => ⟨?_,?_⟩)⟩
  · intro iv
    obtain ⟨u,uy,rfl⟩ := (i.full y v).mp iv
    obtain ⟨d,_,rfl⟩ := cover u uy
    exact (comm d).symm ▸ (read d).mp uy
  · intro vx
    obtain ⟨d,hd,rfl⟩ := (kf (e.map D) v).mp (sub' v vx)
    obtain ⟨d,_,rfl⟩ := (e.full D d).mp hd
    exact (i.full y _).mpr ⟨j d,(read d).mpr vx,comm d⟩
/-- The two-step version: the second forcing is chosen *in the first
extension*. Its conditions need not be checks of ground conditions.
The first poset has size ≤ν<μ, so μ stays a cardinal there. The full
inclusion of the first extensions must commute on ground checks;
it is not required to agree on any reals or new subsets. -/
theorem common_two_small_real_pull (C : M.Models ZFC)
    (hw : M.IsOmega ω) (hm : M.IsInfiniteCardinal I ω μ)
    (wμ : M.mem ω μ) {ν : M.Domain} (νμ : M.mem ν μ)
    (smB : M.CardinalLessOrEqual I B ν)
    (cl : ∀ f, Fn0_d (M:=N) (e.map μ) (e.map ω) f → ∃ f₀, e.map f₀ = f)
    (j : M.Domain → L.Domain) (gj : ∀ a, Gval_d M B R z G a (j a))
    (k : N.Domain → E.Domain) (gk : ∀ a, Gval_d N (e.map B) (e.map R) (e.map z) H a (k a))
    (i : FullMap L E) (comm : ∀ a, i.map (j a) = k (e.map a)) :
    let g := gen.ground_pull_l (ZF.modelsKP Z) W.1 e.map e.inj e.full
    let ZL := preserves_zf_l O Z g
    let ON := image_cond_order_l (ZF.modelsKP Z) W.1 e.map e.inj e.full O
    let ZE := preserves_zf_l ON W gen
    ∀ {P U v : L.Domain} (_OP : Cond_order_d L P U v)
      (_smP : L.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP ZL)) P (j μ))
      {K : E.Domain → Prop} (_probe : Generic_d E (i.map P) (i.map U) (i.map v) K)
      (l : E.Domain → (extension_l E ZE (i.map P) (i.map U) (i.map v) K).Domain)
      (_gl : ∀ a, Gval_d E (i.map P) (i.map U) (i.map v) K a (l a)),
      Generic_d L P U v (K ∘ i.map) ∧ ∀ x, Fn0_d (l (i.map (j ω))) (l (i.map (j ω))) x →
        ∃ τ, Fn_value_d ZL (l ∘ i.map) P U v (j ω) τ (K ∘ i.map) x := by
  intro g ZL ON ZE P U v OP smP K probe l gl
  have km : M.CardinalLessOrEqual I ν μ := ZF.exists_inclusionInjection Z I (hm.1.1.transitive.memberSubset νμ)
  obtain ⟨a,ha⟩ := smB
  obtain ⟨b,hb⟩ := km
  have sm := ZF.exists_compositionInjection Z I ha hb
  have refl := (Structure.Equinumerous.refl Z I μ)
  obtain ⟨r,rinj⟩ := refl
  have closed := subsetCover_of_sequence_closure Z W e hw cl
  have closed' := common_small_subsetCover Z W e O gen closed hw hm sm ⟨r,rinj.1⟩ j gj k gk i comm
  obtain ⟨p,hp⟩ := g.inhabited
  obtain ⟨j₀,jc,jf,ji⟩ := check_map_l O Z g hp
  have eqj : j₀ = j := funext fun d => (gval_check_map_l O Z g hp j₀ jc d (j d)).mp (gj d)
  subst j₀
  have hw' := image_omega_kp_l j ji jf Z (ZF.modelsKP ZL) hw
  have card := small_cardinal_l O C g hw wμ νμ ⟨a,ha⟩ hp j ji jf jc hm.1
  obtain ⟨f,hf⟩ := hm.2
  have hμ' : L.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP ZL)) (j ω) (j μ) :=
    ⟨card,j f,image_injection_l (hEN:=ZL.1) (hPN:=KP.exists_pair (ZF.modelsKP ZL)) j ji jf hf⟩
  exact common_small_real_pull ZL ZE i OP probe closed' hw' hμ' smP l gl

end CommonExtension

end UltimateL.Intro.WeakCollapse
