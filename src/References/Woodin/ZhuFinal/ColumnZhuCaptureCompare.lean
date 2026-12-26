import ColumnZhuCapturedElementaryMap
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 4000000
variable {w η C A : M.Domain} {Φ : List Lr_formula}

/-- Actual native map from the old capture to the evaluated capture.
It is a membership embedding, NOT a full map (new predecessors can
occur).  In particular it yields one genuine ordinal-label map for
every fixed old tree parameter. -/
theorem zhu_capture_compare_map (S : ZhuFiniteAdequateCapture CM w η C A Φ) :
    ∃ J,M.IsSetInjectionFromTo I J S.W0 S.U∧
      (∀a b,Rd_entry_d a b J↔∃x,M.mem x S.X∧Rd_entry_d x a S.F0∧Rd_entry_d x b S.FU)∧
      ∀a b u v,Rd_entry_d a u J→Rd_entry_d b v J→(M.mem a b↔M.mem u v) := by
  obtain ⟨P,prod⟩ := ZF.exists_cartesianProduct Z I S.W0 S.U
  obtainₛ J,jr := ⟪p∈P | ∃a∈S.W0,∃b∈S.U,kpair0_sat_l(p,a,b)∧∃x∈S.X,
    rd_entry0_sat_l(x,a,S.F0)∧rd_entry0_sat_l(x,b,S.FU)⟫
  have read a b : Rd_entry_d a b J↔∃x,M.mem x S.X∧Rd_entry_d x a S.F0∧Rd_entry_d x b S.FU := by
    constructor
    · rintro ⟨p,pp,pJ⟩
      obtain ⟨_,a',_,b',_,pp',x,xx,xa,xb⟩ := (jr p).mp pJ
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M pp pp'
      exact ⟨x,xx,xa,xb⟩
    · rintro ⟨x,xx,xa,xb⟩
      obtain ⟨p,pp⟩ := I.total a b
      have aw := (S.F0iso.function.bound_l xa).2
      have bu := (S.FUiso.function.bound_l xb).2
      have pP := (prod p).mpr ⟨a,aw,b,bu,pp⟩
      exact ⟨p,pp,(jr p).mpr ⟨pP,a,aw,b,bu,pp,x,xx,xa,xb⟩⟩
  have fn : Fn0_d S.W0 S.U J := by
    refine ⟨fun p hp=>by
      obtain ⟨_,a,aw,b,bu,pp,_⟩ := (jr p).mp hp
      exact ⟨a,aw,b,bu,pp⟩,?_,?_⟩
    · intro a aw
      obtain ⟨x,xa⟩ := S.F0iso.onto a aw
      have xx := (S.F0iso.function.bound_l xa).1
      obtain ⟨b,bu,xb⟩ := S.FUiso.function.2.1 x (S.XE _ xx)
      exact ⟨b,bu,(read a b).mpr ⟨x,xx,xa,xb⟩⟩
    · intro a aw b bu c cu ab ac
      obtain ⟨x,xx,xa,xb⟩ := (read a b).mp ab
      obtain ⟨y,_,ya,yc⟩ := (read a c).mp ac
      have eq := S.F0iso.injective x y a xa ya
      subst y
      exact S.FUiso.function.2.2 x (S.XE _ xx) b bu c cu xb yc
  refine ⟨J,⟨fn0_function_l (ZF.modelsKP Z) fn,?_⟩,read,?_⟩
  · intro a b c ac bc
    obtain ⟨x,xx,xa,xc⟩ := (read a c).mp ac
    obtain ⟨y,_,yb,yc⟩ := (read b c).mp bc
    have eq := S.FUiso.injective x y c xc yc
    subst y
    exact S.F0iso.function.2.2 x xx a (S.F0iso.function.bound_l xa).2 b (S.F0iso.function.bound_l yb).2 xa yb
  · intro a b u v au bv
    obtain ⟨x,_,xa,xu⟩ := (read a u).mp au
    obtain ⟨y,_,yb,yv⟩ := (read b v).mp bv
    exact (S.F0iso.member x y a b xa yb).symm.trans (S.FUiso.member x y u v xu yv)

#print axioms zhu_capture_compare_map
end UltimateL.RouteCol
