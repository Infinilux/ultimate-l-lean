import ColumnVpGameInterface
import UltimateL_Intro_GameTurns
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w A T σ τ x r : M.Domain}



theorem arena_clash (hw : M.IsOmega w) (space : Fseq_space_d I w A T)
    (hs : M.IsSetFunctionFromTo I σ T A) (ht : M.IsSetFunctionFromTo I τ T A) :
    ∃ r, M.IsSetFunctionFromTo I r w A ∧ Gm_follows_d I true w σ r ∧
       Gm_follows_d I false w τ r := by
  obtainₛ J, ej := ⟪n ∈ w | Gm_even_d(w,n)⟫ using I
  obtain ⟨r,fr,a,b⟩ := cg_battle_l Z (J := J) hw space (fn0_of_function_l _ hs)
    (fn0_of_function_l _ ht)
  refine ⟨r,fr,?_,?_⟩
  · intro n hn he
    exact a n hn ((ej n).mpr ⟨hn,he⟩)
  · intro n hn he
    exact b n hn (by simpa [Gm_turn_d,ej,hn] using he)

theorem arena_fixed_opponent (space : Fseq_space_d I w A T) (fx : M.IsSetFunctionFromTo I x w A) :
    ∃ τ, M.IsSetFunctionFromTo I τ T A ∧
      ∀ n, M.mem n w → ∀ s, M.IsSetFunctionFromTo I s n A →
        ∀ a, Rd_entry_d (M := M) n a x → Rd_entry_d (M := M) s a τ := by
  obtainₛ (point) τ,ft,et := ⟪s ∈ T ↦ a ∈ A | ∃ n ∈ w, fn0_sat_l(n,A,s) ∧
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

theorem arena_battle (b : Bool) (hw : M.IsOmega w) (space : Fseq_space_d I w A T)
    (hs : M.IsSetFunctionFromTo I σ T A) (fx : M.IsSetFunctionFromTo I x w A) :
    ∃ r, M.IsSetFunctionFromTo I r w A ∧ Gm_follows_d I b w σ r ∧
      ∀ n, M.mem n w → Gm_turn_d I (!b) w n → ∀ a, Rd_entry_d (M := M) n a x →
        Rd_entry_d (M := M) n a r := by
  obtain ⟨τ,ft,et⟩ := arena_fixed_opponent Z space fx
  have two : ∃ r, M.IsSetFunctionFromTo I r w A ∧
      Gm_follows_d I b w σ r ∧ Gm_follows_d I (!b) w τ r := by
    cases b with
    | true => exact arena_clash Z hw space hs ft
    | false =>
      obtain ⟨r,fr,h₁,h₂⟩  := arena_clash Z hw space ft hs
      exact ⟨r,fr,h₂,h₁⟩
  obtain ⟨r,fr,follow,reply⟩ := two
  refine ⟨r,fr,follow,?_⟩
  intro n hn turn a ea
  obtain ⟨s,fs,cut,_⟩ := ds_prefix_l I Z hw fr hn
  obtain ⟨d,_,ed⟩ := fr.2.2 n hn
  exact ft.1.2 s d a (reply n hn turn s cut d ed) (et n hn s fs a ea) ▸ ed

end UltimateL.RouteCol

