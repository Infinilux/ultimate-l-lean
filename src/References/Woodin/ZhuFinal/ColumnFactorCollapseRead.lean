import ColumnBoundedCore
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
variable {M E : Structure.{0}} (ZE : E.Models ZF)
local_alias "KE" => ZF.modelsKP ZE
local_alias "JE" => kp_pair_l KE

def FactorValue {M E : Structure.{0}} (e : FullMap M E) (Q h : E.Domain)
    (f : M.Domain) (a : E.Domain) : Prop :=
  ∃ q,Rd_entry_d (e.map f) q Q ∧ Rd_entry_d q a h

structure FactorCollapseRead (e : FullMap M E) (X : M.Domain) (H Q h B : E.Domain) : Prop where
  trans : E.TransitiveSet B
  total : ∀ f,M.mem f X → ∃ a,E.mem a B ∧ FactorValue e Q h f a
  onto : ∀ a,E.mem a B → ∃ f,M.mem f X ∧ FactorValue e Q h f a
  bounds : ∀ f a,FactorValue e Q h f a → M.mem f X ∧ E.mem a B
  eq_read : ∀ f g a b,FactorValue e Q h f a → FactorValue e Q h g b →
    (a=b ↔ GroundLarge (fun p=>E.mem (e.map p) H) (fun x=>∃ y,Rd_entry_d x y f ∧ Rd_entry_d x y g))
  mem_read : ∀ f g a b,FactorValue e Q h f a → FactorValue e Q h g b →
    (E.mem a b ↔ GroundLarge (fun p=>E.mem (e.map p) H) (fun x=>∃ y z,Rd_entry_d x y f ∧ Rd_entry_d x z g ∧ M.mem y z))

theorem factor_collapse_read (e : FullMap M E) {X : M.Domain} {H Q C T B h : E.Domain}
    (quo : PositiveFactorQuotient ZE e (e.map X) H Q C T) (iso : Wc_iso_d C T B h) :
    FactorCollapseRead e X H Q h B := by
  refine ⟨iso.transitive,?_,?_,?_,?_,?_⟩
  · intro f fx
    obtain ⟨q,qC,fq⟩ := quo.proj.2.2 _ (e.mem.mpr fx)
    obtain ⟨a,aB,qa⟩ := iso.function.2.1 q qC
    exact ⟨a,aB,q,fq,qa⟩
  · intro a aB
    obtain ⟨q,qC,qa⟩ := iso.onto a aB
    obtain ⟨f,fx,fq⟩ := quo.onto q qC
    obtain ⟨f0,fx0,rfl⟩ := (e.full X f).mp fx
    exact ⟨f0,fx0,q,fq,qa⟩
  · rintro f a ⟨q,fq,qa⟩
    exact ⟨e.mem.mp (quo.proj.input_mem_of_pairMember fq),(iso.function.bound_l qa).2⟩
  · rintro f g a b ⟨q,fq,qa⟩ ⟨r,gr,rb⟩
    have eq : a=b ↔ q=r := ⟨fun eq=>iso.injective q (iso.function.bound_l qa).1 r (iso.function.bound_l rb).1
      a (iso.function.bound_l qa).2 qa (eq.symm ▸ rb),fun eq=>(fn0_function_l KE iso.function).1.2 q a b qa (eq.symm ▸ rb)⟩
    exact eq.trans (quo.eq_read f g q r fq gr)
  · rintro f g a b ⟨q,fq,qa⟩ ⟨r,gr,rb⟩
    exact (iso.member q (iso.function.bound_l qa).1 r (iso.function.bound_l rb).1 a (iso.function.bound_l qa).2
      b (iso.function.bound_l rb).2 qa rb).symm.trans (quo.mem_read f g q r fq gr)
#print axioms factor_collapse_read
end UltimateL.RouteCol
