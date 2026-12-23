import UltimateL_WoodinGHHcTruthNative

/-! Extract a native root from a definition over HC. The real
predicate is interpreted by the full set of reals and the candidate
ranges over the carrier, not just its externally selected reals. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
open Pmax
variable {T a w D E R L q h i u v x y n : M.Domain}
variable (dc : Dc_d J w) (real : Baire_d J w R)
variable (φ : Kh_form_m 2)
local_alias "Test" => ghHcCompiled φ

variable (xr : M.mem x R) (oq : M.IsOrdinal q) (sq : M.CardinalLessOrEqual J q w)

def GhHcDefines (w R q x : M.Domain) : Prop :=
  ∀ y, M.mem y R → (Kh_truth_d R (Kh_counted_d w) φ (fun i => [y,q].get i) ↔ y = x)

include real dc xr oq in
set_option maxHeartbeats 2400000 in
theorem gh_hc_truth_root (tt : M.TransitiveSet T)
    (wt : M.mem w T) (rt : M.mem R T) (qt : M.mem q T)
    (dt : M.mem D T) (cert : GhHcCert (M:=M) Test w R R D x q)
    (defn : GhHcDefines (M:=M) φ w R q x) :
    GhNativeRootDecoder (M:=M) T x (ghHcDecode Test) := by
  have xt := tt R rt x xr
  let n : Nonempty {y // M.mem y T} := ⟨⟨x,xt⟩⟩
  let L := rt_model_l T n
  let a : L.Domain := ⟨x,xt⟩
  let v : L.Domain := ⟨q,qt⟩
  have ord : Formula.satisfies (ja_env_l v) (KP.ord0_m .newest) :=
    (rt_model_delta_l tt n (KP.ord0_delta_l .newest) (ja_env_l v)).mpr
      ((KP.ord0_sat_l K _ .newest).mpr oq)
  refine ⟨xt,(gh_raw_od_model_truth L a _ (gh_hc_decode_closed Test)).mpr ⟨v,ord,?_⟩⟩
  intro u
  refine (gh_hc_decode_read Z real tt n Test wt rt u v).trans ?_
  constructor
  · rintro ⟨E,_,ok⟩
    obtain ⟨ur,hit⟩ := gh_hc_cert_read Z dc real φ (fun _ => id) ok
    have eq : u = a := Subtype.ext ((defn u.val ur).mp hit)
    subst u
    exact fun _ => Iff.rfl
  intro h
  have eq : u = a := (rt_model_ext_l Z.1 tt n).eq_of_same_members _ _ h
  subst u
  exact ⟨D,dt,cert⟩

#print axioms gh_hc_truth_root
end UltimateL.Intro.RankMarker
