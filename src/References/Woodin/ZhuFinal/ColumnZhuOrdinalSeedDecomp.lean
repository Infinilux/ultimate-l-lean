import UltimateL_WoodinGHSelectedLimit
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal InnerModel.Relative Descriptive
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Remark44.Bounded
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3000000

/-- The transitive seed from an ordinal predicate and a real has this
finite bounded decomposition, with the literal TC of the real named
separately. No weak-model transitive-closure minimization is used. -/
set_predicate ZhuOrdinalSeedReach / zhuOrdinalSeedReach_m (A p T z) in M using Z.1 :=
  ⟪Formula.satisfies_extensionalEq_iff_eq(z,p)∨Formula.satisfies_extensionalEq_iff_eq(z,A)∨z∈T∨z∈A∨∃a∈A,z∈a⟫

theorem zhuOrdinalSeedReach_delta {n:Nat} (A p T z:Term n):(zhuOrdinalSeedReach_m A p T z).IsDelta0 := by
  dsimp [zhuOrdinalSeedReach_m]
  repeat first | constructor | apply Formula.IsDelta0.atom

set_predicate ZhuOrdinalSeedDecomp / zhuOrdinalSeedDecomp_m (A x S p T) in M using Z.1 :=
  ⟪pair0_sat_l(p,A,x)∧p∈S∧A∈S∧T⊆S∧
    (∀a∈A,a∈S∧∀b∈a,b∈S)∧(∀a∈S,∀b∈a,b∈S)∧
    (∀z∈S,ZhuOrdinalSeedReach(A,p,T,z))⟫

theorem zhuOrdinalSeedDecomp_delta {n:Nat} (A x S p T:Term n):(zhuOrdinalSeedDecomp_m A x S p T).IsDelta0 := by
  dsimp [zhuOrdinalSeedDecomp_m]
  repeat first | apply zhuOrdinalSeedReach_delta | apply pair0_delta_l | constructor | apply Formula.IsDelta0.atom

include Z in
theorem zhu_ordinal_seed_decomp {A x S p T:M.Domain}
    (ord:∀a,M.mem a A→M.IsOrdinal a) (pa:Pair_d M p A x) (tc:Tc_d p S) (tx:Tc_d x T):
    ZhuOrdinalSeedDecomp (M:=M) A x S p T:=by
  have as':M.mem A S:=tc.1 p tc.2.1 A ((pa A).mpr (.inl rfl))
  have xs:M.mem x S:=tc.1 p tc.2.1 x ((pa x).mpr (.inr rfl))
  have ts:=tx.2.2 S tc.1 xs
  have aa a (aA:M.mem a A):M.mem a S∧∀b,M.mem b a→M.mem b S:=by
    have as'':=tc.1 A as' a aA
    exact ⟨as'',fun b ba=>tc.1 a as'' b ba⟩
  obtainₛ D,dr:=⟪z∈S | ZhuOrdinalSeedReach(A,p,T,z)⟫
  have td:M.TransitiveSet D:=by
    intro z zd b bz
    apply (dr b).mpr
    have ⟨zs,reach⟩:=(dr z).mp zd
    refine ⟨tc.1 z zs b bz,?_⟩
    rcases reach with eq|eq|zt|za|⟨a,aA,za⟩
    · exact ((pa b).mp (eq ▸ bz)).elim (fun eq=>.inr (.inl eq)) (fun eq=>.inr (.inr (.inl (eq.symm ▸ tx.2.1))))
    · exact .inr (.inr (.inr (.inl (eq ▸ bz))))
    · exact .inr (.inr (.inl (tx.1 z zt b bz)))
    · exact .inr (.inr (.inr (.inr ⟨z,za,bz⟩)))
    · exact .inr (.inr (.inr (.inr ⟨a,aA,(ord a aA).transitive z za b bz⟩)))
  have pd: M.mem p D:=(dr p).mpr ⟨tc.2.1,.inl rfl⟩
  exact ⟨pa,tc.2.1,as',ts,aa,tc.1,fun z zs=>((dr z).mp (tc.2.2 D td pd z zs)).2⟩

theorem zhu_ordinal_seed_decomp_sound {A x S p T:M.Domain}
    (tx:Tc_d x T) (data:ZhuOrdinalSeedDecomp (M:=M) A x S p T):Seed (M:=M) A x S:=by
  obtain ⟨pa,ps,_as,_,_,tr,reach⟩:=data
  refine ⟨p,pa,tr,ps,?_⟩
  intro U ut pu z zs
  have au:=ut p pu A ((pa A).mpr (.inl rfl))
  have xu:=ut p pu x ((pa x).mpr (.inr rfl))
  rcases reach z zs with eq|eq|zt|za|⟨a,aA,za⟩
  · exact eq.symm ▸ pu
  · exact eq.symm ▸ au
  · exact tx.2.2 U ut xu z zt
  · exact ut A au z za
  · exact ut a (ut A au a aA) z za
#print axioms zhu_ordinal_seed_decomp
#print axioms zhu_ordinal_seed_decomp_sound
end UltimateL.RouteCol
