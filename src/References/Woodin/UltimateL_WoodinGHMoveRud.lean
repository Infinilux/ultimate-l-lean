import UltimateL_WoodinGHMoveRead

/-! A single formula inside each transitive carrier asserts totality
of every rudimentary operation. Its correctness needs KP only outside. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative

variable {S κ B C T F X Y a b w : M.Domain}
local_alias "P₀" => ZF.models_kpi_l Z

open Pmax
variable {D E H R U V L G P Q Y' o p q t f g h i j k l s u v x y z F' μ : M.Domain}

variable {A Z' c d n m N W r α θ : M.Domain} (hw : M.IsOmega w) (dc : Dc_d J w)
variable {δ β γ Ω Z₀ d' l' u' v' : M.Domain}


noncomputable def ghMoveRud : Formula 1 2 :=
  rd_all_m fun k => .forallE (.forallE (.forallE (.existsE
    (rd_graph_m k (.bound 3) (.bound 2) (.bound 1) .newest))))

theorem gh_move_rud_closed : ghMoveRud.FreeClosed :=
  rd_all_closed_l _ fun k => rd_graph_closed_l k _ _ _ _ rfl rfl rfl rfl

include Z in
set_option maxHeartbeats 1800000 in
theorem gh_move_rud_read (tx : M.TransitiveSet X) (n : Nonempty {z // M.mem z X})
    (ρ : Env (rt_model_l X n) 2) :
    Formula.satisfies ρ ghMoveRud ↔ Rd_closed_d X := by
  let L := rt_model_l X n
  have read (k) (a b c t : L.Domain) :=
    (rt_model_delta_l tx n (rd_graph_delta_l k (.bound 3) (.bound 2) (.bound 1) .newest)
      ((((ρ.push a).push b).push c).push t)).trans (rd_graph_sat_l K _ k _ _ _ _)
  simp only [ghMoveRud,rd_all_sat_l,Formula.satisfies_forall_iff,Formula.satisfies_exists_iff]
  constructor
  · intro h k a b c ax bx cx t val
    obtain ⟨u,ok⟩ := h k ⟨a,ax⟩ ⟨b,bx⟩ ⟨c,cx⟩
    exact rd_fun_unique_l Z.1 ((read k ⟨a,ax⟩ ⟨b,bx⟩ ⟨c,cx⟩ u).mp ok) val ▸ u.property
  intro h k a b c
  obtain ⟨t,tx,val⟩ := h.exists_l K k a.property b.property c.property
  exact ⟨⟨t,tx⟩,(read k a b c ⟨t,tx⟩).mpr val⟩

variable (φ : Formula 1 2)

include Z in
theorem gh_move_with_rud (tx : M.TransitiveSet X) :
    GhMovePoint (M:=M) (.conj ghMoveRud φ) X q x ↔
      Rd_closed_d X ∧ GhMovePoint (M:=M) φ X q x := by
  constructor
  · rintro ⟨qx,xx,ok⟩
    obtain ⟨rud,point⟩ := (Formula.satisfies_conj_iff ..).mp ok
    exact ⟨(gh_move_rud_read Z tx _ _).mp rud,qx,xx,point⟩
  rintro ⟨rud,qx,xx,point⟩
  exact ⟨qx,xx,(Formula.satisfies_conj_iff ..).mpr ⟨(gh_move_rud_read Z tx _ _).mpr rud,point⟩⟩

#print axioms gh_move_rud_closed
#print axioms gh_move_rud_read
#print axioms gh_move_with_rud
end UltimateL.Intro.RankMarker
