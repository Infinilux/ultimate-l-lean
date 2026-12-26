import ColumnZhuEffectiveTermUnique
import ColumnLocalRudDegreeMap
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {M E:Structure.{0}}(Z:M.Models ZF)(ZE:E.Models ZF)(e:FullMap M E)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "JE" => kp_pair_l KE
set_option maxHeartbeats 4000000

theorem eff_term_apply_delta {n}(k:Rd_sym)(H C D u x:Term n):
    (effTermApply_m k H C D u x).IsDelta0:=by
  exact .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
    (.conj (kpair0_delta_l ..) (.conj (kpair0_delta_l ..)
      (.existsMem _ (.existsMem _ (.existsMem _
        (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..)
          (.conj (rd_entry0_delta_l ..) (rd_graph_delta_l ..))))))))))))

theorem eff_term_step_delta {n}(w H C h y p D u x:Term n):
    (effTermStep_m w H C h y p D u x).IsDelta0:=by
  exact .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
    (.disj (.conj (num0_delta_l ..) (rd_entry0_delta_l ..))
      (.disj (.conj (num0_delta_l ..) (.atom ..))
        (.disj (.conj (num0_delta_l ..) (.atom ..))
          (.disj (.conj (num0_delta_l ..) (.atom ..))
            (rd_any_delta_l _ _ (fun k=>.conj (num0_delta_l ..) (eff_term_apply_delta ..)))))))))

include Z ZE in
theorem eff_term_step_image {w H C h y p D u x:M.Domain}:
    EffTermStep w H C h y p D u x↔
      EffTermStep (e.map w) (e.map H) (e.map C) (e.map h) (e.map y) (e.map p) (e.map D) (e.map u) (e.map x):=by
  let ρ:Env M 9:=⟨fun i=>[w,H,C,h,y,p,D,u,x].get i,fun _=>w⟩
  let φ:=effTermStep_m (.bound (0:Fin 9)) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 7) (.bound 8)
  exact (effTermStep_sat_l Z.1 K ρ (.bound (0:Fin 9)) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 7) (.bound 8)).symm.trans
    ((delta0_image_l e.map e.inj e.full (eff_term_step_delta ..) ρ).trans
      (effTermStep_sat_l ZE.1 KE (image_env_l e.map ρ) (.bound (0:Fin 9)) (.bound 1) (.bound 2)
        (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8)))

include Z ZE in
theorem eff_term_unfold_image {w H C h y p D:M.Domain}
    (law:∀u x,Rd_entry_d u x D↔M.mem u H∧M.mem x C∧EffTermStep w H C h y p D u x):
    ∀u x,Rd_entry_d u x (e.map D)↔E.mem u (e.map H)∧E.mem x (e.map C)∧
      EffTermStep (e.map w) (e.map H) (e.map C) (e.map h) (e.map y) (e.map p) (e.map D) u x:=by
  intro u x
  constructor
  · intro ux
    obtain ⟨a,b,ab,rfl,rfl⟩:=image_entry_pull_l K ZE.1 e.map e.inj e.full ux
    obtain ⟨ah,bc,step⟩:=(law a b).mp ab
    exact ⟨e.mem.mpr ah,e.mem.mpr bc,(eff_term_step_image Z ZE e).mp step⟩
  · rintro ⟨uh,xc,step⟩
    obtain ⟨a,ah,rfl⟩:=(e.full H u).mp uh
    obtain ⟨b,bc,rfl⟩:=(e.full C x).mp xc
    exact (image_entry_iff_l e.map e.inj e.full (KP.exists_pair K) ZE.1 ..).mp
      ((law a b).mpr ⟨ah,bc,(eff_term_step_image Z ZE e).mpr step⟩)

#print axioms eff_term_step_image
#print axioms eff_term_unfold_image
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
