import ColumnFactorLosDelta
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/-- A bounded formula for an explicit finite-operation transitive seed.
It enumerates exactly α ∪ x ∪ ⋃x ∪ {S,x,{S,x}}. No assertion about
an unbounded minimal transitive closure is hidden in this formula. -/
set_predicate FactorFiniteSeed / factorFiniteSeed_m (S x a T) in M :=
  ⟪∃ p ∈ T,pair0_sat_l(p,S,x) ∧
    (∀ y ∈ T,y ∈ a ∨ y ∈ x ∨ (∃ z ∈ x,y ∈ z) ∨ y ∈ p ∨ y=p) ∧
    a ⊆ T ∧ x ⊆ T ∧ (∀ z ∈ x,z ⊆ T) ∧ p ⊆ T⟫

theorem factorFiniteSeed_delta {d} (S x a T : Term d) :
    (factorFiniteSeed_m S x a T).IsDelta0 :=
   .existsMem _ (.conj (pair0_delta_l ..)
    (.conj (.forallMem _ (.disj (.mem _ _) (.disj (.mem _ _) (.disj (.existsMem _ (.mem _ _))
      (.disj (.mem _ _) (.atom _ _ _))))))
    (.conj (.atom _ _ _) (.conj (.atom _ _ _) (.conj (.forallMem _ (.atom _ _ _)) (.atom _ _ _))))))

include Z in
theorem finite_seed_read {S x a T : M.Domain} (spec : FactorFiniteSeed (M:=M) S x a T) :
    ∀ y,M.mem y T ↔ M.mem y a ∨ M.mem y x ∨ (∃ z,M.mem z x ∧ M.mem y z) ∨
      y=S ∨ y=x ∨ ∃ p,Pair_d M p S x ∧ y=p := by
  obtain ⟨p,pT,pp,read,as,xs,un,ps⟩ := spec
  intro y
  constructor
  · intro yt
    rcases read y yt with h|h|h|h|h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (((pp y).mp h).elim Or.inl (fun e=>.inr (.inl e)))))
    · exact .inr (.inr (.inr (.inr (.inr ⟨p,pp,Z.1.eq_of_same_members y p h⟩))))
  · rintro (h|h|⟨z,zx,yz⟩|h|h|⟨q,qp,rfl⟩)
    · exact as y h
    · exact xs y h
    · exact un z zx y yz
    · exact ps y ((pp y).mpr (.inl h))
    · exact ps y ((pp y).mpr (.inr h))
    · exact (Z.1.eq_of_same_members p y (fun z=>(pp z).trans (qp z).symm)) ▸ pT

include Z in
theorem finite_seed_unique {S x a T U : M.Domain}
    (t : FactorFiniteSeed (M:=M) S x a T) (u : FactorFiniteSeed (M:=M) S x a U) : T=U :=
  Z.1.eq_of_same_members T U (fun y=>(finite_seed_read Z t y).trans (finite_seed_read Z u y).symm)

include Z in
theorem finite_seed_exists (S x a : M.Domain) : ∃ T,FactorFiniteSeed (M:=M) S x a T := by
  obtain ⟨p,pp⟩ := KP.exists_pair K S x
  obtain ⟨X,xr⟩ := KP.exists_union K x
  obtain ⟨A,ar⟩ := KP.exists_unionOfTwo K a x
  obtain ⟨B,br⟩ := KP.exists_unionOfTwo K A X
  obtain ⟨C,cr⟩ := KP.exists_unionOfTwo K B p
  obtain ⟨T,tr⟩ := KP.exists_insert K C p
  have read y : M.mem y T ↔ M.mem y a ∨ M.mem y x ∨ (∃ z,M.mem z x ∧ M.mem y z) ∨
      M.mem y p ∨ y=p := by
    rw [tr y,cr y,br y,ar y,xr y]
    exact ⟨fun h=>h.elim (fun h=>h.elim (fun h=>h.elim
      (fun h=>h.elim Or.inl (fun t=>.inr (.inl t)))
      (fun t=>.inr (.inr (.inl t)))) (fun t=>.inr (.inr (.inr (.inl t))))) (fun t=>.inr (.inr (.inr (.inr t)))),
      fun h=>h.elim (fun t=>.inl (.inl (.inl (.inl t)))) (fun h=>h.elim (fun t=>.inl (.inl (.inl (.inr t))))
        (fun h=>h.elim (fun t=>.inl (.inl (.inr t))) (fun h=>h.elim (fun t=>.inl (.inr t)) Or.inr)))⟩
  exact ⟨T,p,(read p).mpr (.inr (.inr (.inr (.inr rfl)))),pp,
    fun y yt=>((read y).mp yt).elim Or.inl (fun h=>.inr (h.elim Or.inl (fun h=>.inr (h.elim Or.inl
      (fun h=>.inr (h.elim Or.inl (fun e=>.inr (e ▸ fun _=>Iff.rfl)))))))),
    fun y ya=>(read y).mpr (.inl ya),fun y yx=>(read y).mpr (.inr (.inl yx)),
    fun z zx y yz=>(read y).mpr (.inr (.inr (.inl ⟨z,zx,yz⟩))),
    fun y yp=>(read y).mpr (.inr (.inr (.inr (.inl yp))))⟩

#print axioms finite_seed_exists
#print axioms factorFiniteSeed_delta
end UltimateL.RouteCol
