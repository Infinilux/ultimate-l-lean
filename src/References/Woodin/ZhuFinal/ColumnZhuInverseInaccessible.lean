import ColumnActualGenericMap
import ColumnZhuOriginalWindowActual
import YesMetaZFC.Model.Forcing.Ground.Inaccessible
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
universe u v
variable {N:Structure.{u}} {M:Structure.{v}} (CN:N.Models ZFC) (Z:M.Models ZF) (e:FullMap N M)
local_alias "W"=>ZFC.models_zf_l CN
local_alias "I"=>kp_pair_l (ZF.modelsKP W)
local_alias "J"=>kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 3500000

/-- True inaccessibility descends to the actual choice ground.
The larger power set need not itself be in the smaller model. -/
theorem zhu_inverse_inaccessible_down {w κ:N.Domain}
    (reg:M.IsRegularCardinal J (e.map κ)) (str:M.IsStrongLimitCardinal J (e.map κ))
    (above:M.mem (e.map w) (e.map κ)) :
    N.mem w κ∧N.IsRegularCardinal I κ∧N.IsStrongLimitCardinal I κ := by
  have r:=image_regular_down_l W Z e.map e.inj e.full reg
  have c:=r.isCardinal
  refine ⟨e.mem.mp above,r,c,?_⟩
  intro α aκ Y power
  obtain ⟨P,pow⟩:=ZF.exists_powerSet Z (e.map α)
  have incl:M.MemberSubset (e.map Y) P:=by
    intro x xx
    obtain ⟨y,yy,rfl⟩:=(e.full Y x).mp xx
    exact (pow _).mpr ((image_subset_iff_l e.map e.inj e.full).mpr ((power y).mp yy))
  have small:=str.2 _ (e.mem.mpr aκ) P pow
  have no:N.CardinalLessOrEqual I κ Y→False:=by
    rintro ⟨f,fi⟩
    obtain ⟨g,gi⟩:=ZF.exists_inclusionInjection Z J incl
    have inj:=image_injection_l (hEN:=Z.1) (hPN:=KP.exists_pair (ZF.modelsKP Z)) e.map e.inj e.full fi
    have big:=ZF.exists_compositionInjection Z J inj gi
    exact small.2 (ZF.equinumerous_of_cardinalLessOrEqual Z J small.1 big)
  obtain ⟨β,F,oβ,fn,onto⟩:=ZFC.ordinal_enum_l CN I Y
  obtain ⟨μ,f,cm,bj⟩:=ZF.bounded_cardinal_l I W oβ (ZFC.surjection_bound_l I CN fn onto)
  have mκ:N.mem μ κ:=by
    rcases cm.1.trichotomy W.1 c.1 (KP.difference_exists_d (ZF.modelsKP W)) (KP.intersection_exists_d (ZF.modelsKP W) μ κ) with h|h|h
    · have eq:=W.1.eq_of_same_members μ κ h
      exact (no ⟨f,eq ▸ bj.1⟩).elim
    · exact h
    · obtain ⟨j,jj⟩:=ZF.exists_inclusionInjection W I (cm.1.transitive.memberSubset h)
      exact (no (ZF.exists_compositionInjection W I jj bj.1)).elim
  obtain ⟨g,gi⟩:=ZF.exists_inverseBijection W I bj
  obtain ⟨j,jj⟩:=ZF.exists_inclusionInjection W I (c.1.transitive.memberSubset mκ)
  exact ⟨ZF.exists_compositionInjection W I gi.1 jj,fun eq=>no (by
    obtain ⟨r,ri⟩:=eq.symm W I
    exact ⟨r,ri.1⟩)⟩

#print axioms zhu_inverse_inaccessible_down
end UltimateL.RouteCol
