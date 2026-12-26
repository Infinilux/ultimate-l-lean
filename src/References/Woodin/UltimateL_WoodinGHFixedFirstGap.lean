import UltimateL_WoodinGHNestedChange
import UltimateL_WoodinGHLimitCapture
import UltimateL_WoodinGHBoundedNativeImage
import UltimateL_WoodinGHSeedDCWithoutChoice

/-!
The last interval before the first true root is detected without naming its generating seed.
-/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Pmax LargeCardinal Stationary
open UltimateL.Sealing UltimateL.Sealing.Levy
open UltimateL.Intro.RankMarker

open UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Measure FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z

variable {w R κ A S U Y α X B D F V i T C E q x b : M.Domain}
variable {β a t γ L : M.Domain}
variable (real : Baire_d J w R) (dc : Dc_d J w) (ar : M.MemberSubset A R)
    (seed : Seed (M:=M) A R S) (first : GhFirstRootAt (M:=M) S x β)

include real seed first ar in
/-- One support at which the original decoder starts to persist.
No real seed at all can already be ready strictly between that support
and the first successful height. The decoder is not moved to the
auxiliary seed: only the ready property is moved back. -/
theorem gh_first_root_ready_gap :
    ∃ a, M.mem a β ∧ ∃ q, M.IsOrdinal q ∧
      (∀ γ, M.mem a γ → (γ = β ∨ M.mem γ β) → M.IsLimitOrdinal γ →
        ∀ Y, Ja_d (M:=M) S γ Y → GhFixedHit (M:=M) Y q x) ∧
      ∀ γ, M.mem a γ → M.mem γ β →
        ∀ B T, M.MemberSubset B R → Seed (M:=M) B R T →
          ∀ Y, Ja_d (M:=M) T γ Y → ∀ ty : M.mem T Y, ¬ GhReadyAt (M:=M) T Y ty := by
  obtain ⟨⟨U,lev,tu,⟨su,ready⟩,dec⟩,minimal⟩ := first
  obtain ⟨lim,ord⟩ := gh_native_jensen_ready_height Z lev tu su ready
  have wk := gh_native_ready_above_omega Z real seed lev tu su ready
  have wu := ((ord w).mp wk).1
  obtain ⟨a,ab,L,q,jl,wl,_,_,keep⟩ := gh_native_root_support Z lim seed.transitive lev real.1 wu dec
  have save (γ) (ag : M.mem a γ) (gb : γ = β ∨ M.mem γ β)
      (lg : M.IsLimitOrdinal γ) (T) (jt : Ja_d (M:=M) S γ T) :=
    keep T (ja_mono_l S P₀ (lg.1.transitive a ag) jl.2 jt.2)
      (ja_mono_l S P₀ (show M.MemberSubset γ β from gb.elim
        (fun h _ t => h ▸ t) (lim.1.transitive γ)) jt.2 lev.2)
      (ja_transitive_l S P₀ seed.transitive jt.2) (plain_jensen_limit_rud Z lg jt)
  have hq := (save β ab (.inl rfl) lim U lev).1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,pair,_⟩ :=
    (gh_root_tape_read Z tu (plain_jensen_limit_rud Z lim lev) real.1 wu).mp hq
  refine ⟨a,ab,q,(oc_pair_types_l J Z (gh_pair_cert_ambient Z pair)).2.2,
    fun γ h g l Y j => (save γ h g l Y j).1,?_⟩
  intro γ ag gb B T _ v Y jt ty good
  have lg := (gh_native_jensen_ready_height Z jt
    (ja_transitive_l T P₀ v.transitive jt.2) ty good).1
  obtain ⟨W,jw⟩ := ja_value_exists_l S P₀ γ
  have jw' : Ja_d (M:=M) S γ W := ⟨lg.1,jw⟩
  exact minimal γ gb ⟨W,jw',ja_transitive_l S P₀ seed.transitive jw,
    gh_nested_seed_change Z real v jt ty good ar seed jw',
    (save γ ag (.inr gb) lg W jw').2⟩

include real seed first ar in
set_option maxHeartbeats 3000000 in
/-- Cofinality is already witnessed in every full same-real inner
model with DC, although that model need have neither A nor the decoder chart.
No elementary transfer of the quantifier "is cofinal" is used. -/
theorem gh_first_root_inner_cof_omega {N : Structure.{0}} (W : N.Models ZF)
    (e : FullMap N M) (inner : Im_d e.map) {v r : N.Domain}
    (low : Baire_d (kp_pair_l (ZF.modelsKP W)) v r)
    (same : e.map r = R) (choice : Dc_d (kp_pair_l (ZF.modelsKP W)) v) :
    ∃ b : N.Domain, e.map b = β ∧ N.IsCofinality (kp_pair_l (ZF.modelsKP W)) v b := by
  obtain ⟨a,ab,_,_,_,gap⟩ := gh_first_root_ready_gap Z real ar seed first
  obtain ⟨U,lev,_,⟨su,ready⟩,_⟩ := first.1
  obtain ⟨b,eb⟩ := inner.ord _ lev.1
  obtain ⟨c,cb,ec⟩ := (e.full b a).mp (eb.symm ▸ ab)
  have ob : N.IsOrdinal b :=
    (KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full).mpr (eb.symm ▸ lev.1)
  obtain ⟨T,t⟩ := seed_exists W r r
  obtain ⟨Y,j⟩ := ja_value_exists_l T (ZF.models_kpi_l W) b
  have own : Ja_d (M:=N) T b Y := ⟨ob,j⟩
  have jt : Ja_d (M:=M) (e.map T) β (e.map Y) :=
    ⟨lev.1,eb ▸ ja_value_image_l e.map e.inj e.full j⟩
  have ext : Seed (M:=M) R R (e.map T) := by
    have k := t.image Z W inner
    rw [same] at k
    exact k
  have rr : M.MemberSubset R R := fun _ => id
  obtain ⟨ty,good⟩ := gh_nested_seed_change Z real seed lev su ready rr ext jt
  obtain ⟨_,sy,inside⟩ := gh_ready_pull W Z e
    (ja_transitive_l (e.map T) P₀ ext.transitive jt.2) ty good
  obtain ⟨γ,D,less,cf,cg,_,_,jd,td,_,zy,ok⟩ := gh_nested_ready W low choice t own sy inside cb
  rcases less with ⟨rfl,_⟩|⟨gb,_⟩
  · exact ⟨γ,eb,cf⟩
  have up : Ja_d (M:=M) (e.map T) (e.map γ) (e.map D) :=
    ⟨(KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full).mp jd.1,
      ja_value_image_l e.map e.inj e.full jd.2⟩
  exact (gap (e.map γ) (ec ▸ e.mem.mpr cg) (eb ▸ e.mem.mpr gb) R (e.map T) rr ext
    (e.map D) up (e.mem.mpr zy) (gh_ready_at_full_image Z W e td zy ok)).elim

include real dc seed first ar in
/-- In particular one may take B = R. Both the ordinal and a genuine
countable cofinal sequence are then in L(R), independently of A. -/
theorem gh_first_root_seed_cof_omega (br : M.MemberSubset B R)
    (t : Seed (M:=M) B R T) :
    let N := relativeModel Z T
    let W := la_model_zf_l T Z t.transitive
    ∃ v b : N.Domain, v.val = w ∧ b.val = β ∧ N.IsOmega v ∧
      N.IsCofinality (kp_pair_l (ZF.modelsKP W)) v b := by
  intro N W
  let inner := la_inner_l Z t.transitive
  let e : FullMap N M := ⟨Subtype.val,inner.inj,inner.full⟩
  obtain ⟨v,low⟩ := Wadge.reflect_reals Z W inner (r:=t.real Z) real
  have ev := KP.kp_omega_image_eq_l (ZF.modelsKP W) K e.map e.inj e.full low.1 real.1
  obtain ⟨b,eb,cf⟩ := gh_first_root_inner_cof_omega Z real ar seed first W e inner low rfl
    (gh_relative_dc_of_dc Z real dc br t v low.1)
  exact ⟨v,b,ev,eb,low.1,cf⟩

#print axioms gh_first_root_ready_gap
#print axioms gh_first_root_inner_cof_omega
#print axioms gh_first_root_seed_cof_omega
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
