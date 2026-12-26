import ColumnGroundBoundedWitness
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

def GroundLarge {M : Structure.{0}} (G : M.Domain → Prop) (P : M.Domain → Prop) : Prop :=
  ∃ p,G p ∧ ∀ x,M.mem x p → P x

include Z in
theorem ground_truth_read {n : Nat} {p : Formula 1 n} {fs u : Fin n→M.Domain} {x V R : M.Domain}
    (all : ∀ i,Fn0_d R V (fs i))
    (read : ∀ i,Rd_entry_d x (u i) (fs i)) :
    GroundTruthAt p fs x ↔ Formula.satisfies (⟨u,fun _=>x⟩ : Env M n) p := by
  constructor
  · rintro ⟨v,vr,h⟩
    have eq : v=u := funext fun i=>(fn0_function_l K (all i)).1.2 x _ _ (vr i) (read i)
    exact eq ▸ h
  · exact fun h=>⟨u,read,h⟩

theorem ground_truth_env {n} {fs : Fin n→M.Domain} {x R V : M.Domain}
    (all : ∀ i,Fn0_d R V (fs i)) (xr : M.mem x R) :
    ∃ u : Fin n→M.Domain,∀ i,Rd_entry_d x (u i) (fs i) :=
  Classical.axiomOfChoice (fun i=> (all i).2.1 x xr |>.imp fun _ h=>h.2)

theorem large_truth_congr {R : M.Domain} {G : M.Domain→Prop} {A B : M.Domain→Prop}
    (sub : ∀ p,G p → M.MemberSubset p R)
    (read : ∀ x,M.mem x R → (A x ↔ B x)) : GroundLarge G A ↔ GroundLarge G B :=
  ⟨fun ⟨p,pg,pa⟩=>⟨p,pg,fun x xp=>(read x (sub p pg x xp)).mp (pa x xp)⟩,
    fun ⟨p,pg,pb⟩=>⟨p,pg,fun x xp=>(read x (sub p pg x xp)).mpr (pb x xp)⟩⟩

theorem large_truth_and {P L : M.Domain} {G : M.Domain→Prop} {A B : M.Domain→Prop}
    (order : ∀ p q,Rd_entry_d p q L → M.MemberSubset p q)
    (gen : Generic_d M P L P G) :
    GroundLarge G (fun x=>A x ∧ B x) ↔ GroundLarge G A ∧ GroundLarge G B := by
  constructor
  · rintro ⟨p,pg,hit⟩
    exact ⟨⟨p,pg,fun x xp=>(hit x xp).1⟩,⟨p,pg,fun x xp=>(hit x xp).2⟩⟩
  · rintro ⟨⟨p,pg,ap⟩,⟨q,qg,bq⟩⟩
    obtain ⟨r,rg,rp,rq⟩ := gen.directed p q pg qg
    exact ⟨r,rg,fun x xr=>⟨ap x (order r p rp x xr),bq x (order r q rq x xr)⟩⟩

theorem positive_condition_nonempty {w R S P : M.Domain}
    (real : Baire_d J w R) (pc : ∀ p,M.mem p P ↔ M.MemberSubset p R ∧ RelPositive R S p)
    {p} (pp : M.mem p P) : ∃ x,M.mem x p := by
  obtain ⟨z,_,zw⟩ := real.1.1.1
  obtain ⟨x,xf,_⟩ := fn0_constant_l K (A:=w) zw
  obtain ⟨y,_,yp,_⟩ := ((pc p).mp pp).2 x ((real.2 x).mpr (fn0_function_l K xf))
  exact ⟨y,yp⟩

theorem large_truth_not {w R S P L : M.Domain} {G : M.Domain→Prop} {A : M.Domain→Prop}
    (real : Baire_d J w R)
    (pc : ∀ p,M.mem p P ↔ M.MemberSubset p R ∧ RelPositive R S p)
    (order : ∀ p q,Rd_entry_d p q L ↔ M.mem p P ∧ M.mem q P ∧ M.MemberSubset p q)
    (gen : Generic_d M P L P G)
    (code : ∃ B,∀ x,M.mem x B ↔ M.mem x R ∧ A x) :
    GroundLarge G (fun x=>¬ A x) ↔ ¬ GroundLarge G A := by
  constructor
  · rintro ⟨p,pg,pa⟩ ⟨q,qg,qa⟩
    obtain ⟨r,rg,rp,rq⟩ := gen.directed p q pg qg
    obtain ⟨x,xr⟩ := positive_condition_nonempty Z real pc (gen.proper r rg).1
    exact pa x (((order r p).mp rp).2.2 x xr) (qa x (((order r q).mp rq).2.2 x xr))
  · intro no
    obtain ⟨B,br⟩ := code
    rcases positive_generic_decides Z real pc order gen (A:=B) with ⟨p,pg,pb⟩|⟨p,pg,pb⟩
    · exact (no ⟨p,pg,fun x xp=>((br x).mp (pb x xp)).2⟩).elim
    · exact ⟨p,pg,fun x xp ax=>pb x xp ((br x).mpr ⟨((pc p).mp (gen.proper p pg).1).1 x xp,ax⟩)⟩

#print axioms ground_truth_read
#print axioms large_truth_not
end UltimateL.RouteCol
