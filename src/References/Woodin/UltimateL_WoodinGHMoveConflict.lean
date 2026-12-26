import UltimateL_WoodinGHMoveMatrix
import UltimateL_WoodinGHHullCountableRoot

/-! If a collapsed candidate is the desired real, its positive entries
must also include a spurious entry from a different carrier. Reflect that
carrier once more while fixing the now countable ordinal. -/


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


variable {I : M.Domain} (φ : Formula 1 2) (cl : φ.FreeClosed)
    (gap : GhIndexedGap Z w R θ I x f g)

include cl gap in
theorem gh_move_conflict (ord : M.IsOrdinal r) (sr : M.CardinalLessOrEqual J r w)
    (tb : M.TransitiveSet B) (wb : M.mem w B) (point : GhMovePoint (M:=M) φ B r x) :
    ∃ C y p, M.TransitiveSet C ∧ M.mem w C ∧ M.mem y R ∧
      GhMovePoint (M:=M) φ C r y ∧ M.mem p y ∧ ¬ M.mem p x := by
  apply Classical.byContradiction
  intro no
  apply gh_gap_no_hc_graph Z (ghMoveMatrix φ) (gh_move_matrix_closed φ cl)
    (gh_move_matrix_delta φ) ord sr gap
  intro p
  constructor
  · intro px
    exact ⟨B,(gh_move_matrix_read Z gap.real.1 φ cl gap.real).mpr ⟨tb,wb,x,gap.xr,px,point⟩⟩
  rintro ⟨C,yes⟩
  obtain ⟨tc,wc,y,yr,py,read⟩ := (gh_move_matrix_read Z gap.real.1 φ cl gap.real).mp yes
  exact Classical.byContradiction fun np => no ⟨C,y,p,tc,wc,yr,read,py,np⟩

include dc hw cl in
theorem gh_move_shrink (real : Baire_d J w R) (ord : M.IsOrdinal r)
    (sr : M.CardinalLessOrEqual J r w) (tb : M.TransitiveSet B) (wb : M.mem w B)
    (yr : M.mem y R) (point : GhMovePoint (M:=M) φ B r y) :
    ∃ A C j, GhHullMap Z w B A C j ∧ M.mem w A ∧ M.mem y A ∧
      M.mem r C ∧ Rd_entry_d r r j ∧ GhMovePoint (M:=M) φ C r y := by
  have yh := (gh_counted_omega_reals Z hw).2 y (fn0_of_function_l K ((real.2 y).mp yr))
  obtain ⟨A,C,j,a,h,wa,ya,ac,ar,_,sub,_,sup,read⟩ :=
    gh_move_point Z hw dc φ cl tb wb yh ord point ord sr (fun _ => id)
  obtain rfl := Z.1.eq_of_same_members a r fun z => ⟨sub z,sup z⟩
  exact ⟨A,C,j,h,wa,ya,ac,ar,read⟩

#print axioms gh_move_conflict
#print axioms gh_move_shrink
end UltimateL.Intro.RankMarker
