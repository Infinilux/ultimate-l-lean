import UltimateL_Intro_GameTurns

/-!
# An internal strategy against prescribed moves

Every play by either opponent is tested. Strategy clashing uses internal
recursion on the model's ω, not an iteration in the metatheory.
-/

namespace UltimateL.Intro.Wadge
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}


variable (Z : M.Models ZF) {w T σ τ x r : M.Domain}
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

theorem clash (hw : M.IsOmega w) (space : Fseq_space_d I w w T)
    (hs : M.IsSetFunctionFromTo I σ T w) (ht : M.IsSetFunctionFromTo I τ T w) :
    ∃ r, M.IsSetFunctionFromTo I r w w ∧ Gm_follows_d I true w σ r ∧
       Gm_follows_d I false w τ r := by
  obtainₛ J, ej := ⟪n ∈ w | Gm_even_d(w,n)⟫ using I
  obtain ⟨r,fr,a,b⟩ := cg_battle_l Z (J := J) hw space (fn0_of_function_l _ hs)
    (fn0_of_function_l _ ht)
  refine ⟨r,fr,?_,?_⟩
  · intro n hn he
    exact a n hn ((ej n).mpr ⟨hn,he⟩)
  · intro n hn he
    exact b n hn (by simpa [Gm_turn_d,ej,hn] using he)

theorem fixed_opponent (space : Fseq_space_d I w w T) (fx : M.IsSetFunctionFromTo I x w w) :
    ∃ τ, M.IsSetFunctionFromTo I τ T w ∧
      ∀ n, M.mem n w → ∀ s, M.IsSetFunctionFromTo I s n w →
        ∀ a, Rd_entry_d (M := M) n a x → Rd_entry_d (M := M) s a τ := by
  obtainₛ (point) τ,ft,et := ⟪s ∈ T ↦ a ∈ w | ∃ n ∈ w, fn0_sat_l(n,w,s) ∧
    Rd_entry_d(n,a,x)⟫ using I
  case value =>
    intro s hs
    obtain ⟨n,hn,fs⟩ := (space s).mp hs
    obtain ⟨a,ha,ea⟩ := fx.2.2 n hn
    refine ⟨a,ha,⟨n,hn,fn0_of_function_l _ fs,ea⟩,?_⟩
    rintro b ⟨m,_,fs',eb⟩
    obtain rfl := fs.2.1.eq Z.1 (fn0_function_l (ZF.modelsKP Z) fs').2.1
    exact fx.1.2 n a b ea eb
  exact ⟨τ,ft,fun n hn s fs a ea =>
    (et s a).mpr ⟨(space s).mpr ⟨n,hn,fs⟩,n,hn,fn0_of_function_l _ fs,ea⟩⟩

theorem battle (b : Bool) (hw : M.IsOmega w) (space : Fseq_space_d I w w T)
    (hs : M.IsSetFunctionFromTo I σ T w) (fx : M.IsSetFunctionFromTo I x w w) :
    ∃ r, M.IsSetFunctionFromTo I r w w ∧ Gm_follows_d I b w σ r ∧
      ∀ n, M.mem n w → Gm_turn_d I (!b) w n → ∀ a, Rd_entry_d (M := M) n a x →
        Rd_entry_d (M := M) n a r := by
  obtain ⟨τ,ft,et⟩ := fixed_opponent Z space fx
  have two : ∃ r, M.IsSetFunctionFromTo I r w w ∧
      Gm_follows_d I b w σ r ∧ Gm_follows_d I (!b) w τ r := by
    cases b with
    | true => exact clash Z hw space hs ft
    | false =>
      obtain ⟨r,fr,h₁,h₂⟩ := clash Z hw space ft hs
      exact ⟨r,fr,h₂,h₁⟩
  obtain ⟨r,fr,follow,reply⟩ := two
  refine ⟨r,fr,follow,?_⟩
  intro n hn turn a ea
  obtain ⟨s,fs,cut,_⟩ := ds_prefix_l I Z hw fr hn
  obtain ⟨d,_,ed⟩ := fr.2.2 n hn
  exact ft.1.2 s d a (reply n hn turn s cut d ed) (et n hn s fs a ea) ▸ ed

end UltimateL.Intro.Wadge
