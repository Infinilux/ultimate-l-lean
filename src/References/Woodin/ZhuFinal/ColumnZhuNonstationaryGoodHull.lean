import ColumnZhuBadOfFailure
import ColumnZhuBadFamily

namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
variable {M:Structure.{0}} (CM:M.Models ZFC)
local_alias "Z"=>ZFC.models_zf_l CM
local_alias "I"=>kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 4000000

/-- Use actual nonstationarity of the very same signed bad family to
produce one genuine closure function and the good-hull property.
No assertion about a general stationary-tower truth relation. -/
theorem zhu_good_hull_of_nonstationary {φ:Formula 1 4} (hc:φ.FreeClosed)
    {ω χ V X c RX D C S:M.Domain}
    (src:Smem_d I c X RX) (tr:M.TransitiveSet X)
    (hw:M.IsOmega ω) (cert:Zc_model_d I ω c X RX)
    (wX:M.mem ω X)
    (q t σ a:(smdl_structure_l I (R:=RX) src.1.2.1).Domain)
    (qo:Cond_order_d M q.val t.val q.val)
    (space:Fseq_space_d I ω X S)
    (bad:∀N,M.mem N C↔ZhuBadShell Z φ hc ω χ V X q.val t.val σ.val a.val D N)
    (nonstat:¬Cs_stationary_d I ω X S C) :
    ∃ f,M.IsSetFunctionFromTo I f S X∧
      VpQueryGoodHull CM φ src ⟨ω,wX⟩ q t σ a cert hw χ V f (fun x=>M.mem x D):=by
  obtain ⟨f₀,fn₀,_⟩:=ZF.exists_constantFunction Z I (source:=S) wX
  have avoiding:∃ f,M.IsSetFunctionFromTo I f S X∧∀Y,M.mem Y C→¬Fs_closed_d I ω f Y:=by
    apply Classical.byContradiction
    intro no
    have all f (fn:M.IsSetFunctionFromTo I f S X):∃Y,M.mem Y C∧Fs_closed_d I ω f Y:=by
      apply Classical.byContradiction
      intro none
      exact no ⟨f,fn,fun Y yC closed=>none ⟨Y,yC,closed⟩⟩
    obtain ⟨Y,yC,_⟩:=all f₀ fn₀
    exact nonstat ⟨⟨space,fun Y hy=>((bad Y).mp hy).1,⟨Y,yC⟩,all⟩,fun Y hy=>((bad Y).mp hy).2.1⟩
  obtain ⟨f,fn,avoid⟩:=avoiding
  refine ⟨f,fn,?_⟩
  intro N cN H B π j cB RB P' Q' G collapse closed k V' χπ vπ x s hwB A ZA p u σ' a' τ' b' p' σπ aπ bg pg xf force named
  apply Classical.byContradiction
  intro wrong
  exact avoid N ((bad N).mpr (zhu_bad_of_failure Z hc hw src tr cert collapse qo χπ vπ hwB σ' a' τ' b' p' σπ aπ bg pg s xf force named wrong)) closed

#print axioms zhu_good_hull_of_nonstationary
end YesMetaZFC.SetTheory.Stationary
