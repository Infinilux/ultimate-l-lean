import UBMaximalTraceCone
import UBRelativePositiveGame
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka
open UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 2000000

set_predicate VpDegreeEquiv / vpDegreeEquiv_m (S x y) in M using Z.1,K :=
  ⟪RelLe(S,x,y) ∧ RelLe(S,y,x)⟫
set_predicate VpDegreeMin / vpDegreeMin_m (S B g o x i) in M using Z.1,K :=
  ⟪(∃ z ∈ B,VpDegreeEquiv(S,x,z) ∧ rd_entry0_sat_l(z,i,g) ∧
      (∀ k ∈ i,∀ y ∈ B,VpDegreeEquiv(S,x,y) → ¬ rd_entry0_sat_l(y,k,g))) ∨
     (i = o ∧ ∀ z ∈ B,¬ VpDegreeEquiv(S,x,z))⟫

/-- Actual dense minimum construction for the positive forcing.
Every ground ordinal section g has a same-degree invariant
representative on a stronger positive condition C. -/
theorem vp_positive_ordinal_min {R S B g γ o : M.Domain}
    (sub : M.MemberSubset B R) (positive : RelPositive R S B)
    (ord : M.IsOrdinal γ) (og : M.mem o γ)
    (gf : M.IsSetFunctionFromTo J g R γ) :
    ∃ C f,M.MemberSubset C B ∧ RelPositive R S C ∧
      M.IsSetFunctionFromTo J f R γ ∧
      (∀ x y i j,Rd_entry_d x i f → Rd_entry_d y j f → VpDegreeEquiv (M:=M) S x y → i=j) ∧
      ∀ x,M.mem x C → ∃ a,Rd_entry_d x a g ∧ Rd_entry_d x a f := by
  have trans x y z (h : VpDegreeEquiv (M:=M) S x y) (k : VpDegreeEquiv (M:=M) S y z) :
      VpDegreeEquiv (M:=M) S x z :=
    ⟨rel_le_trans Z h.1 k.1,rel_le_trans Z k.2 h.2⟩
  have flip x y (h : VpDegreeEquiv (M:=M) S x y) : VpDegreeEquiv (M:=M) S y x := ⟨h.2,h.1⟩
  have refl x : VpDegreeEquiv (M:=M) S x x := ⟨rel_le_refl Z S x,rel_le_refl Z S x⟩
  have unique x i j (ig : M.mem i γ) (jg : M.mem j γ)
      (hi : VpDegreeMin (M:=M) S B g o x i) (hj : VpDegreeMin (M:=M) S B g o x j) : i=j := by
    rcases hi with ⟨z,zB,xz,zi,no⟩|⟨ie,n⟩
    · rcases hj with ⟨y,yB,xy,yj,ny⟩|⟨je,m⟩
      · rcases KP.ordinal_trichotomy_l K (ord.mem ig) (ord.mem jg) with eq|lt|gt
        · exact eq
        · exact (ny i lt z zB xz zi).elim
        · exact (no j gt y yB xy yj).elim
      · exact (m z zB xz).elim
    · rcases hj with ⟨y,yB,xy,_,_⟩|⟨je,_⟩
      · exact (n y yB xy).elim
      · exact (Z.1.eq_of_same_members _ _ ie).trans (Z.1.eq_of_same_members _ _ je).symm
  have val x (xr : M.mem x R) : ∃ i,M.mem i γ ∧ VpDegreeMin (M:=M) S B g o x i := by
    by_cases ex : ∃ y,M.mem y B ∧ VpDegreeEquiv (M:=M) S x y
    · obtain ⟨y,yB,xy⟩ := ex
      obtain ⟨a,ag,ya⟩ := gf.2.2 y (sub y yB)
      obtainₛ D,dr := ⟪i ∈ γ | ∃ z ∈ B,VpDegreeEquiv(S,x,z) ∧ rd_entry0_sat_l(z,i,g)⟫
      obtain ⟨i,iD,least⟩ := KP.mem_minimal_exists_d K ⟨a,(dr a).mpr ⟨ag,y,yB,xy,ya⟩⟩
      obtain ⟨ig,z,zB,xz,zi⟩ := (dr i).mp iD
      exact ⟨i,ig,.inl ⟨z,zB,xz,zi,fun k ki y yB xy yk=>least k
        ((dr k).mpr ⟨ord.transitive i ig k ki,y,yB,xy,yk⟩) ki⟩⟩
    · exact ⟨o,og,.inr ⟨fun _=>Iff.rfl,fun z zB xz=>ex ⟨z,zB,xz⟩⟩⟩
  have bound x i (h : VpDegreeMin (M:=M) S B g o x i) : M.mem i γ := by
    rcases h with ⟨z,zB,_,zi,_⟩|⟨ie,_⟩
    · exact gf.output_mem_of_pairMember zi
    · exact (Z.1.eq_of_same_members _ _ ie).symm ▸ og
  obtainₛ (point) f,ff,fr := ⟪x ∈ R ↦ i ∈ γ | VpDegreeMin(S,B,g,o,x,i)⟫ using J
  case unique =>
    intro x xr i j mi mj
    exact unique x i j (bound x i mi) (bound x j mj) mi mj
  have invariant x y i j (xi : Rd_entry_d x i f) (yj : Rd_entry_d y j f) (xy : VpDegreeEquiv (M:=M) S x y) :
      i=j := by
    obtain ⟨_,mi⟩ := (fr x i).mp xi
    obtain ⟨_,mj⟩ := (fr y j).mp yj
    have ig := bound x i mi
    have jg := bound y j mj
    apply unique x i j ig jg mi
    rcases mj with ⟨z,zB,yz,zj,no⟩|⟨je,no⟩
    · exact .inl ⟨z,zB,trans x y z xy yz,zj,fun k kj a aB xa ak=>no k kj a aB (trans y x a (flip x y xy) xa) ak⟩
    · exact .inr ⟨je,fun z zB xz=>no z zB (trans y x z (flip x y xy) xz)⟩
  obtainₛ C,law := ⟪x ∈ B | ∃ a,rd_entry0_sat_l(x,a,g) ∧ rd_entry0_sat_l(x,a,f)⟫
  refine ⟨C,f,fun x xc=>((law x).mp xc).1,?_,ff,invariant,fun x xc=>((law x).mp xc).2⟩
  intro c cr
  obtain ⟨x,xr,xB,cx⟩ := positive c cr
  obtain ⟨i,ig,xi⟩ := ff.2.2 x xr
  rcases ((fr x i).mp xi).2 with ⟨z,zB,xz,zi,no⟩|⟨_,bad⟩
  · obtain ⟨j,_,zj⟩ := ff.2.2 z (sub z zB)
    obtain rfl := invariant x z i j xi zj xz
    exact ⟨z,sub z zB,(law z).mpr ⟨zB,i,zi,zj⟩,rel_le_trans Z cx xz.1⟩
  · exact (bad x xB (refl x)).elim

#print axioms vp_positive_ordinal_min
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
