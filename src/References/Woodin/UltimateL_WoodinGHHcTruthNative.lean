import UltimateL_WoodinGHHcTruthBase

/-! The native decoder binds its own naturals, reals and small
certificate. All unbounded HC quantifiers have already been compiled
into the real test. -/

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
variable {B T w D R i u v : M.Domain}
variable (real : Baire_d J w R)
variable (φ : Kh_form_m 2)
local_alias "Test" => ghHcCompiled φ

noncomputable def ghHcDecode (ψ : Rt_form_m 4) : Formula 1 2 :=
  .existsE (.existsE (.existsE (.conj (ghHcBase_m (.bound 2) (.bound 1))
    (ghHcCert_m ψ (.bound 2) (.bound 1) (.bound 1) .newest (.bound 3) (.bound 4)))))

theorem gh_hc_decode_closed (ψ : Rt_form_m 4) : (ghHcDecode ψ).FreeClosed :=
  ⟨ghHcBase_m_freeClosed _ _ rfl rfl,
    ghHcCert_m_freeClosed ψ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl⟩

variable (tt : M.TransitiveSet T) (ne : Nonempty {v // M.mem v T})
local_alias "N₀" => rt_model_l T ne

include tt real in
set_option maxHeartbeats 2000000 in
theorem gh_hc_decode_read (ψ : Rt_form_m 4) (wt : M.mem w T) (rt : M.mem R T)
    (u v : (N₀).Domain) :
    Formula.satisfies (⟨Fin.cases u (fun _ => v),fun _ => v⟩ : Env (N₀) 2) (ghHcDecode ψ) ↔
      ∃ D, M.mem D T ∧ GhHcCert (M:=M) ψ w R R D u.val v.val := by
  let ρ : Env (N₀) 2 := ⟨Fin.cases u (fun _ => v),fun _ => v⟩
  have read (i B D : (N₀).Domain) :=
    (rt_model_delta_l tt ne
      (gh_hc_cert_delta ψ (.bound 2) (.bound 1) (.bound 1) .newest (.bound 3) (.bound 4))
      (((ρ.push i).push B).push D)).trans (ghHcCert_sat_l Z ψ Z _ _ _ _ _ _ _)
  simp only [ghHcDecode,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    ghHcBase_sat_l (rt_model_ext_l Z.1 tt ne)]
  constructor
  · rintro ⟨i,B,D,base,hit⟩
    obtain ⟨iw,br⟩ := (gh_hc_base Z real tt ne wt rt i B).mp base
    have cert : GhHcCert (M:=M) ψ i.val B.val B.val D.val u.val v.val := (read i B D).mp hit
    exact ⟨D.val,D.property,iw ▸ br ▸ cert⟩
  rintro ⟨D,dt,cert⟩
  exact ⟨⟨w,wt⟩,⟨R,rt⟩,⟨D,dt⟩,(gh_hc_base Z real tt ne wt rt ⟨w,wt⟩ ⟨R,rt⟩).mpr ⟨rfl,rfl⟩,
    (read ⟨w,wt⟩ ⟨R,rt⟩ ⟨D,dt⟩).mpr cert⟩

#print axioms gh_hc_decode_closed
#print axioms gh_hc_decode_read
end UltimateL.Intro.RankMarker
