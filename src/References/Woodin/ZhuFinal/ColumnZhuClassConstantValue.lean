import ColumnZhuActualClassOrder
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {M E:Structure.{0}}(Z:M.Models ZF)(ZE:E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 4000000

include Z in
theorem zhu_constant_section {R S a:M.Domain}
    (loc:∀x,M.mem x R→∀U,Seed (M:=M) S x U→La_d U a):
    ∃f,FactorConst R a f∧ZhuSection R S f:=by
  obtain ⟨V,vr⟩:=KP.exists_pair K a a
  have av:= (vr a).mpr (.inl rfl)
  obtain ⟨f,ff,fr⟩:=fn0_constant_l K (A:=R) av
  have const:FactorConst R a f:=fun x y=>(fr x y).trans
    (and_congr_right fun _=>⟨fun eq=>fun _=>eq▸Iff.rfl,Z.1.eq_of_same_members y a⟩)
  refine ⟨f,const,V,ff,?_⟩
  intro x y xy
  obtain ⟨xr,rfl⟩:=(fr x y).mp xy
  obtain ⟨U,seed⟩:=seed_exists Z S x
  exact ⟨U,seed,loc x xr U seed⟩

include Z ZE in
theorem zhu_constant_class_value {e:FullMap M E} {w R S D b C μ P L o a:M.Domain}{H:E.Domain}
    (base:ZhuClassBase Z e w R S D b C μ P L o H)
    (loc:∀x,M.mem x R→∀U,Seed (M:=M) S x U→La_d U a):
    ∃f v,FactorConst R a f∧ZhuClassValue Z e R S o H f v:=by
  obtain ⟨f,fc,fs⟩:=zhu_constant_section Z loc
  obtain ⟨v,cv⟩:=zhu_class_value_exists Z ZE base fs
  exact ⟨f,v,fc,cv⟩

include Z ZE in
/-- A fixed finite deck of actual constants; no simultaneous
choice of real-indexed witnesses enters the class product. -/
theorem zhu_constant_class_deck {e:FullMap M E} {w R S D b C μ P L o:M.Domain}{H:E.Domain}
    (base:ZhuClassBase Z e w R S D b C μ P L o H){n:Nat}(a:Fin n→M.Domain)
    (loc:∀i x,M.mem x R→∀U,Seed (M:=M) S x U→La_d U (a i)):
    ∃f:Fin n→M.Domain,∃v:Fin n→E.Domain,
      (∀i,FactorConst R (a i) (f i))∧∀i,ZhuClassValue Z e R S o H (f i) (v i):=by
  have ex i:=zhu_constant_class_value Z ZE base (loc i)
  let f:Fin n→M.Domain:=fun i=>Classical.choose (ex i)
  let v:Fin n→E.Domain:=fun i=>Classical.choose (Classical.choose_spec (ex i))
  exact ⟨f,v,fun i=>(Classical.choose_spec (Classical.choose_spec (ex i))).1,
    fun i=>(Classical.choose_spec (Classical.choose_spec (ex i))).2⟩

#print axioms zhu_constant_section
#print axioms zhu_constant_class_value
#print axioms zhu_constant_class_deck
end UltimateL.RouteCol
