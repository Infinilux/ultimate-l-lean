import ColumnZhuMixedBit
import ColumnZhuAbsorbedTopTruth
import ColumnZhuQueryOrdinalTrees
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 6000000

/-- Same seven fixed parameters evaluated in the actual principal
model of the symmetric real union and the ordinal generator. -/
set_predicate ZhuSeedGuard / zhuSeedGuard_m (T S R s x f g u) in M using Z.1,K :=
  ⟪(∃ p,pair0_sat_l(p,S,R)∧tc_sat_l(p,T))∧
    la_sat_l(T,S)∧la_sat_l(T,R)∧la_sat_l(T,s)∧la_sat_l(T,x)∧la_sat_l(T,f)∧la_sat_l(T,g)∧la_sat_l(T,u)⟫

noncomputable def zhuSeedBit : Formula 1 7 :=
  .existsE (.conj (zhuSeedGuard_m .newest (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7))
    (la_rel_m zhuBitFormula .newest (fun i=>.bound i.succ)))

theorem zhuSeedBit_closed : zhuSeedBit.FreeClosed :=
  ⟨zhuSeedGuard_m_freeClosed _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl,
   la_rel_closed_l zhuBitFormula zhuBitFormula_closed _ _ rfl (fun _=>rfl)⟩

theorem zhuSeedBit_read (ρ:Env M 7) :
    Formula.satisfies ρ zhuSeedBit ↔
      ∃ T,Seed (M:=M) (ρ.bound 0) (ρ.bound 1) T ∧
        ∃ η:Env (relativeModel Z T) 7,
          (∀ i,(η.bound i).val=ρ.bound i) ∧
          Formula.satisfies η zhuBitFormula := by
  simp only [zhuSeedBit,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,zhuSeedGuard_sat_l Z,
    Env.push]
  constructor
  · rintro ⟨T,⟨⟨p,pp,tc⟩,hS,hR,hs,hx,hf,hg,hu⟩,body⟩
    let a : Fin 7 → (relativeModel Z T).Domain := Fin.cases ⟨ρ.bound 0,hS⟩
      (Fin.cases ⟨ρ.bound 1,hR⟩ (Fin.cases ⟨ρ.bound 2,hs⟩ (Fin.cases ⟨ρ.bound 3,hx⟩
        (Fin.cases ⟨ρ.bound 4,hf⟩ (Fin.cases ⟨ρ.bound 5,hg⟩ (fun _=>⟨ρ.bound 6,hu⟩))))))
    have read i : (a i).val=ρ.bound i := Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i=>Fin.cases rfl (fun j=>j.elim0) i)))))) i
    let η : Env (relativeModel Z T) 7 := ⟨a,fun _=>a 0⟩
    exact ⟨T,⟨p,pp,tc⟩,η,read,(la_rel_sat_l (ZF.models_kpi_l Z) T tc.1 zhuBitFormula zhuBitFormula_closed η
      (ρ.push T) .newest (fun i=>.bound i.succ) rfl (fun i=>(read i).symm)).mp body⟩
  · rintro ⟨T,⟨p,pp,tc⟩,η,read,body⟩
    have mem i : La_d T (ρ.bound i) := read i ▸ (η.bound i).property
    exact ⟨T,⟨⟨p,pp,tc⟩,mem 0,mem 1,mem 2,mem 3,mem 4,mem 5,mem 6⟩,
      (la_rel_sat_l (ZF.models_kpi_l Z) T tc.1 zhuBitFormula zhuBitFormula_closed η
        (ρ.push T) .newest (fun i=>.bound i.succ) rfl (fun i=>(read i).symm)).mpr body⟩

#print axioms zhuSeedBit_read
end UltimateL.RouteCol
