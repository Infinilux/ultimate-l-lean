import UltimateL_WoodinGHLarsonClosedRangePlay
import UltimateL_WoodinGHOrdinalGameLocalization

/-! Transfer the concrete closure-family output to the no-II premise of
the independently checked projection theorem. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem gh_larson_no_second_of_sound_closed_ranges
    {w D H O Runs P Q B τ E W : M.Domain}
    (hw : M.IsOmega w) (turns : M.MemberSubset O w)
    (runs : M.IsFunctionSpace J Runs w D)
    (Wspec : ∀ y, M.mem y W ↔ M.mem y Runs ∧ GhLarsonSoundRun w P Q B τ E y)
    (slices : ∀ σ, Fn0_d H D σ → ∃ X Hx en,
      M.MemberSubset X D ∧ Fseq_space_d J w X Hx ∧ M.MemberSubset Hx H ∧
      M.IsSetFunctionFromTo J en O X ∧ M.IsSetSurjectiveOnto J en O X ∧
      (∀ h, M.mem h Hx → ∀ p, Rd_entry_d h p σ → M.mem p X) ∧
      ∀ G x, Fn0_d w w x → GhLarsonFilterOn P Q B X G →
        GhLarsonValueOn w τ G x → M.mem x E) :
    ¬ ∃ σ, GhOrdinalWin (M:=M) false w D H O Runs W σ := by
  rintro ⟨σ,sf,win⟩
  obtain ⟨X,Hx,en,xD,words,hH,ef,onto,closed,sound⟩ := slices σ sf
  obtain ⟨y,yf,_,off,range⟩ := gh_larson_closed_range_play Z hw words hH turns ef onto
    (fn0_function_l K sf) closed
  have yD : M.IsSetFunctionFromTo J y w D := by
    refine ⟨yf.1,yf.2.1,?_⟩
    intro n nw
    obtain ⟨p,px,np⟩ := yf.2.2 n nw
    exact ⟨p,xD p px,np⟩
  have yR := (runs y).mpr yD
  have follows : GhOrdinalPlay (M:=M) false w D H O σ y := by
    intro n nw no h _ hf sub a _ na
    exact off n nw no h ((ds_restrict_iff_l J (fn0_function_l K hf) yD.1).mpr sub) a na
  have yes : GhLarsonSoundRun w P Q B τ E y := by
    intro Y G x hy xf gf value
    have eq : Y = X := by
      apply Z.1.eq_of_same_members Y X
      intro p
      exact (hy p).trans ⟨fun ⟨i,ip⟩ => (range p).mp
        ⟨i,(yf.2.1 i).mpr ⟨p,ip⟩,ip⟩,
        fun px => let ⟨i,_,ip⟩ := (range p).mpr px; ⟨i,ip⟩⟩
    exact sound G x xf (eq ▸ gf) value
  exact win y yR follows ((Wspec y).mpr ⟨yR,yes⟩)

#print axioms gh_larson_no_second_of_sound_closed_ranges
end UltimateL.Intro.RankMarker
