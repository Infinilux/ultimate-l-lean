import UBDerivedBranchDeckName
import YesMetaZFC.Model.Forcing.Extension.Generic
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 5000000

noncomputable def vpDeckForceDigit : Formula 1 3:=rd_entry0_m (.bound 0) (.bound 1) (.bound 2)
theorem vpDeckForceDigit_closed:vpDeckForceDigit.FreeClosed:=rd_entry0_m_freeClosed _ _ _ rfl rfl rfl
noncomputable def vp_force_deck_digit_m : Formula 1 7 :=
  .existsE (.existsE (.conj (check_m (.bound 6) (.bound 4) (.bound 1))
    (.conj (check_m (.bound 6) (.bound 5) .newest)
      (force_at_m vpDeckForceDigit (fun i=>([.bound 1,.newest,.bound 7]:List (Term 9)).get i)
        (.bound 2) (.bound 3) (.bound 2) (.bound 8)))))

theorem vp_force_deck_digit_closed:vp_force_deck_digit_m.FreeClosed:=by
  simp only [vp_force_deck_digit_m,Definitional.Formula.FreeClosed]
  exact ⟨check_m_freeClosed _ _ _ rfl rfl rfl,check_m_freeClosed _ _ _ rfl rfl rfl,
    force_at_closed_l _ _ _ _ _ _ vpDeckForceDigit_closed
      (fun i=>Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i=>Fin.elim0 i))) i) rfl rfl rfl rfl⟩

def VpForcedDeckDigit (Q L i a b τ p:M.Domain):Prop:=
  ∃ u v,Check_d M b i u∧Check_d M b a v∧
    Forces_d M Q L Q vpDeckForceDigit ⟨fun j=>[u,v,τ].get j,fun _=>u⟩ p

include Z in
theorem vp_force_deck_digit_read (ρ:Env M 7):Formula.satisfies ρ vp_force_deck_digit_m↔
    VpForcedDeckDigit (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) (ρ.bound 3) (ρ.bound 4) (ρ.bound 5) (ρ.bound 6) := by
  simp only [vp_force_deck_digit_m,VpForcedDeckDigit,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    check_sat_l M Z.1,force_at_sat_l]
  apply exists_congr;intro u;apply exists_congr;intro v
  apply and_congr_right;intro _;apply and_congr_right;intro _
  exact forces_env_l Z.1 _ vpDeckForceDigit_closed _ _ (fun i=>Fin.cases rfl
    (Fin.cases rfl (Fin.cases rfl (fun i=>Fin.elim0 i))) i) _



#print axioms vp_force_deck_digit_read
end UltimateL.HODSeat.RelativeDegree.Vopenka
