import ColumnGenericCountableSection
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
variable {M E : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem factor_member_const (e : FullMap M E) {X R H Q h B f g z : _} {a b : E.Domain}
    (read : FactorCollapseRead e X H Q h B)
    (ff : FactorValue e Q h f a) (gg : FactorValue e Q h g b)
    (c : FactorConst (M:=M) R z g) (sub : ∀p,E.mem (e.map p) H → M.MemberSubset p R) :
    E.mem a b ↔ GroundLarge (fun p=>E.mem (e.map p) H) (fun x=>∃ y,Rd_entry_d x y f ∧ M.mem y z) := by
  refine (read.mem_read f g a b ff gg).trans (large_truth_congr sub ?_)
  intro x xr
  constructor
  · rintro ⟨y,z',xy,xz,yz⟩
    have eq := ((factor_const_read Z c x z').mp xz).2
    exact ⟨y,xy,eq ▸ yz⟩
  · rintro ⟨y,xy,yz⟩
    exact ⟨y,z,xy,(factor_const_read Z c x z).mpr ⟨xr,rfl⟩,yz⟩

include Z in
theorem factor_equal_const (e : FullMap M E) {X R H Q h B f g z : _} {a b : E.Domain}
    (read : FactorCollapseRead e X H Q h B)
    (ff : FactorValue e Q h f a) (gg : FactorValue e Q h g b)
    (c : FactorConst (M:=M) R z g) (sub : ∀p,E.mem (e.map p) H → M.MemberSubset p R) :
    a=b ↔ GroundLarge (fun p=>E.mem (e.map p) H) (fun x=>Rd_entry_d x z f) := by
  refine (read.eq_read f g a b ff gg).trans (large_truth_congr sub ?_)
  intro x xr
  constructor
  · rintro ⟨y,xy,xz⟩
    exact ((factor_const_read Z c x y).mp xz).2 ▸ xy
  · intro xy
    exact ⟨z,xy,(factor_const_read Z c x z).mpr ⟨xr,rfl⟩⟩

theorem factor_constants_compare (e : FullMap M E) {w R S P L X f g u v : M.Domain} {H Q h B a b : E.Domain}
    (real : Baire_d J w R) (pc : ∀ p,M.mem p P ↔ M.MemberSubset p R ∧ RelPositive R S p)
    (gen : Generic_d M P L P (fun p=>E.mem (e.map p) H))
    (read : FactorCollapseRead e X H Q h B) (ff : FactorValue e Q h f a) (gg : FactorValue e Q h g b)
    (c : FactorConst (M:=M) R u f) (d : FactorConst (M:=M) R v g) :
    (a=b ↔ u=v) ∧ (E.mem a b ↔ M.mem u v) := by
  have sub p (pg : E.mem (e.map p) H) := ((pc p).mp (gen.proper p pg).1).1
  have large (p : Prop) : GroundLarge (fun t=>E.mem (e.map t) H) (fun _=>p) ↔ p := by
    constructor
    · rintro ⟨t,tg,l⟩
      obtain ⟨x,xt⟩ := positive_condition_nonempty Z real pc (gen.proper t tg).1
      exact l x xt
    · intro yes
      obtain ⟨t,tg⟩ := gen.inhabited
      exact ⟨t,tg,fun _ _=>yes⟩
  exact ⟨(factor_equal_const Z e read ff gg d sub).trans ((large_truth_congr sub
      (fun x xr=> (factor_const_read Z c x v).trans (iff_of_eq (propext ⟨fun h=>h.2.symm,fun h=>⟨xr,h.symm⟩⟩)))).trans (large _)),
    (factor_member_const Z e read ff gg d sub).trans ((large_truth_congr sub (fun x xr=>by
      constructor
      · rintro ⟨y,xy,yv⟩
        exact ((factor_const_read Z c x y).mp xy).2 ▸ yv
      · intro uv
        exact ⟨u,(factor_const_read Z c x u).mpr ⟨xr,rfl⟩,uv⟩)).trans (large _))⟩
#print axioms factor_constants_compare
end UltimateL.RouteCol
