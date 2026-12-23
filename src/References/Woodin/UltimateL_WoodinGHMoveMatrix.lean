import UltimateL_WoodinGHMoveRead

/-! Relativization turns the existence of a candidate carrier into a
bounded matrix. The tested digit and the ordinal are outside that carrier. -/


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

set_predicate GhMoveFrame / ghMoveFrame_m (B q p y) in M :=
  ⟪(∀ a ∈ B, ∀ z ∈ a, z ∈ B) ∧ q ∈ B ∧ p ∈ y ∧ ∃ w ∈ B, omega0_sat_l(w) ∧ Fn0_d(w,w,y)⟫

theorem gh_move_frame_delta {n} (B q p y : Term n) :
    (ghMoveFrame_m B q p y).IsDelta0 :=
  .conj (.forallMem _ (.forallMem _ (.mem _ _))) (.conj (.mem _ _) (.conj (.mem _ _)
    (.existsMem _ (.conj (omega0_delta_l _) (fn0_delta_l ..)))))

variable (φ : Formula 1 2) (cl : φ.FreeClosed)

noncomputable def ghMoveSlots : Fin 2 → Term 4 :=
  Fin.cases .newest (fun _ => .bound 3)

noncomputable def ghMoveMatrix : Formula 1 3 :=
  .existsMem .newest (.conj (ghMoveFrame_m (.bound 1) (.bound 3) (.bound 2) .newest)
    (lr_rel_m φ (.bound 1) ghMoveSlots))

include cl in
theorem gh_move_matrix_closed : (ghMoveMatrix φ).FreeClosed := by
  have h := lr_rel_closed_l φ cl (.bound (1 : Fin 4)) ghMoveSlots rfl
    (Fin.cases rfl (fun _ => rfl))
  exact (Formula.existsMem_freeClosed _ _).mpr ⟨rfl,ghMoveFrame_m_freeClosed _ _ _ _ rfl rfl rfl rfl,h⟩

theorem gh_move_matrix_delta : (ghMoveMatrix φ).IsDelta0 :=
  .existsMem _ (.conj (gh_move_frame_delta ..) (lr_rel_delta_l ..))

noncomputable def ghMovePat (cl : φ.FreeClosed) : BinarySchema 1 :=
  ⟨Definitional.ClosedFormula.of_open (ghMoveMatrix φ) (gh_move_matrix_closed φ cl)⟩

include hw in
theorem gh_move_matrix_read (real : Baire_d J w R) :
    (ghMovePat φ cl).denote (ja_env_l q) p B ↔
      M.TransitiveSet B ∧ M.mem w B ∧
        ∃ y, M.mem y R ∧ M.mem p y ∧ GhMovePoint (M:=M) φ B q y := by
  have rel (tb : M.TransitiveSet B) (y) (yb : M.mem y B) (qb : M.mem q B) :=
    sc_relative_sat_l tb ⟨⟨y,yb⟩⟩ φ cl
      (⟨Fin.cases ⟨y,yb⟩ (fun _ => ⟨q,qb⟩),fun _ => ⟨q,qb⟩⟩ : Env (rt_model_l B ⟨⟨y,yb⟩⟩) 2)
      ((((ja_env_l q).push p).push B).push y) (.bound 1) ghMoveSlots rfl
      (Fin.cases rfl (fun _ => rfl))
  rw [ghMovePat,BinarySchema.read_open,ghMoveMatrix,Formula.satisfies_existsMem_iff]
  simp only [Formula.satisfies_conj_iff,ghMoveFrame_sat_l Z.1]
  constructor
  · rintro ⟨y,yb,⟨tb,qb,py,v,vb,nat,fn⟩,ok⟩
    obtain rfl := (omega0_iff_l P₀ hw).mp nat
    exact ⟨tb,vb,y,(real.2 y).mpr (fn0_function_l K fn),py,qb,yb,(rel tb y yb qb).mp ok⟩
  rintro ⟨tb,wb,y,yr,py,qb,yb,ok⟩
  exact ⟨y,yb,⟨tb,qb,py,w,wb,(omega0_iff_l P₀ hw).mpr rfl,fn0_of_function_l K ((real.2 y).mp yr)⟩,
    (rel tb y yb qb).mpr ok⟩

#print axioms gh_move_frame_delta
#print axioms gh_move_matrix_closed
#print axioms gh_move_matrix_delta
#print axioms gh_move_matrix_read
end UltimateL.Intro.RankMarker
