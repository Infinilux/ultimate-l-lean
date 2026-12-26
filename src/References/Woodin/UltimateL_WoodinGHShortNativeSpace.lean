import UltimateL_WoodinGHShortFormula

/-! Stable assignment spaces are absolute between a transitive rudimentary
carrier and the ambient model. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {T : M.Domain} (tr : M.TransitiveSet T)
  (nt : Nonempty {x // M.mem x T}) (rud : Rd_closed_d T)
local_alias "N" => rt_model_l T nt
local_alias "P" => gh_rud_pair Z rud
local_alias "I" => rt_pair_l tr nt Z.1 P


theorem gh_short_space_read (w X D : (N).Domain) :
    GhShortSpace_d I w X D ↔ GhStableSpace Z w.val X.val D.val := by
  have fn := rt_function_from_l tr nt Z.1 (KP.exists_pair K) P
  have change := gh_rud_update Z tr nt rud
  constructor
  · intro h f fd
    let v : (N).Domain := ⟨f,tr D.val D.property f fd⟩
    obtain ⟨ff,all⟩ := h v fd
    refine ⟨(fn v w X).mp ff,?_⟩
    intro i iw y yx g up
    let j : (N).Domain := ⟨i,tr w.val w.property i iw⟩
    let z : (N).Domain := ⟨y,tr X.val X.property y yx⟩
    obtain ⟨u,ud,up'⟩ := all j iw z yx
    have eq : g = u.val := senv_update_unique_l J Z.1 up ((change v j z u).mp up')
    exact eq.symm ▸ (show M.mem u.val D.val from ud)
  intro h f fd
  obtain ⟨ff,all⟩ := h f.val fd
  refine ⟨(fn f w X).mpr ff,?_⟩
  intro i iw y yx
  obtain ⟨g,up,_⟩ := senv_update_exists_l J Z ff (show M.mem i.val w.val from iw)
    (show M.mem y.val X.val from yx)
  have gd := all i.val iw y.val yx g up
  let v : (N).Domain := ⟨g,tr D.val D.property g gd⟩
  exact ⟨v,gd,(change f i y v).mpr up⟩

#print axioms gh_short_space_read
end UltimateL.Intro.RankMarker
