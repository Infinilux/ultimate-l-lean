import UBRelativeQuotient
namespace UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 2000000

/-- A reader of a packed strategy code, free of the original
possibly external ordinal section. All plays and coordinates
are actual reals, and E is the old uniform enumeration. -/
set_predicate RelResponseValue / relResponseValue_m (w R S E L H σ n d v) in M using J,Z.1 :=
  ⟪∃ r∈R,Gm_follows_d[false] (w,σ,r) ∧
    ∃ x∈R,∃ y∈R,re_sat_l(L,r,x) ∧ re_sat_l(H,r,y) ∧
      RelLe(S,x,y) ∧ RelDegree(R,S,y,d) ∧
      ∃ e,rd_entry0_sat_l(y,e,E) ∧ rd_entry0_sat_l(n,v,e)⟫

/-- Read a genuine section from a response strategy: use the unique
admissible response value when available, otherwise the same fixed
zero. This uses no choice of degree representative. -/
def RelCanonicalRead (w R S E L H σ n F D V z h : M.Domain) : Prop :=
  RelSection D F V h ∧ ∀ d,M.mem d D→∀ a,Rd_entry_d d a F →
    ∀ v,Rd_entry_d d v h ↔
      ((M.mem v V ∧ M.mem v a ∧ RelResponseValue Z w R S E L H σ n d v ∧
        ∀ b,M.mem b V→M.mem b a→RelResponseValue Z w R S E L H σ n d b→b=v) ∨
      (v=z ∧ ¬∃ u,M.mem u V ∧ M.mem u a ∧ RelResponseValue Z w R S E L H σ n d u ∧
        ∀ b,M.mem b V→M.mem b a→RelResponseValue Z w R S E L H σ n d b→b=u))

include Z in
theorem section_reader_exists {w R S E L H σ n F D V z B : M.Domain}
    (ff : M.IsSetFunctionFromTo J F D B) (zV : M.mem z V)
    (zero : ∀ d a,Rd_entry_d d a F→M.mem z a) :
    ∃ h,RelCanonicalRead Z w R S E L H σ n F D V z h := by
  obtainₛ (point) h,hf,hr := ⟪d ∈ D ↦ v ∈ V | ∃ a,rd_entry0_sat_l(d,a,F) ∧
    ((v ∈ V ∧ v ∈ a ∧ RelResponseValue(w,R,S,E,L,H,σ,n,d,v) ∧
       ∀ b∈V,b ∈ a → RelResponseValue(w,R,S,E,L,H,σ,n,d,b) →
         b = v) ∨
      (v = z ∧
        ¬∃ u∈V,u ∈ a ∧ RelResponseValue(w,R,S,E,L,H,σ,n,d,u) ∧
          ∀ b∈V,b ∈ a → RelResponseValue(w,R,S,E,L,H,σ,n,d,b) →
            b = u))⟫ using J
  case value =>
    intro d dd
    obtain ⟨a,_,da⟩ := ff.2.2 d dd
    by_cases ex : ∃ u,M.mem u V ∧ M.mem u a ∧ RelResponseValue Z w R S E L H σ n d u ∧
      ∀ b,M.mem b V→M.mem b a→RelResponseValue Z w R S E L H σ n d b→b=u
    · obtain ⟨v,vV,va,rv,uniq⟩ := ex
      refine ⟨v,vV,⟨a,da,.inl ⟨vV,va,rv,uniq⟩⟩,?_⟩
      rintro b ⟨a',da',hit⟩
      have eq : a'=a := ff.1.2 _ _ _ da' da
      subst a'
      exact hit.elim (fun ⟨bV,ba,rb,_⟩=>(uniq b bV ba rb).symm)
        (fun ⟨_,no⟩=>(no ⟨v,vV,va,rv,uniq⟩).elim)
    · refine ⟨z,zV,⟨a,da,.inr ⟨rfl,ex⟩⟩,?_⟩
      rintro b ⟨a',da',hit⟩
      have eq : a'=a := ff.1.2 _ _ _ da' da
      subst a'
      exact hit.elim (fun q=>(ex ⟨b,q⟩).elim) (fun p=>p.1.symm)
  have value (d : M.Domain) (dd : M.mem d D) (a : M.Domain) (da : Rd_entry_d d a F) (v : M.Domain) : Rd_entry_d d v h ↔
      (M.mem v V ∧ M.mem v a ∧ RelResponseValue Z w R S E L H σ n d v ∧
        ∀ b,M.mem b V→M.mem b a→RelResponseValue Z w R S E L H σ n d b→b=v) ∨
      (v=z ∧ ¬∃ u,M.mem u V ∧ M.mem u a ∧ RelResponseValue Z w R S E L H σ n d u ∧
        ∀ b,M.mem b V→M.mem b a→RelResponseValue Z w R S E L H σ n d b→b=u) := by
    constructor
    · intro hv
      obtain ⟨_,a',da',p⟩ := (hr d v).mp hv
      have eq : a'=a := ff.1.2 _ _ _ da' da
      exact eq ▸ p
    · intro p
      exact (hr d v).mpr ⟨dd,a,da,p⟩
  exact ⟨h,⟨fn0_of_function_l K hf,fun d a v da hv=>
    ((value d (ff.input_mem_of_pairMember da) a da v).mp hv).elim
      (fun p=>p.2.1) (fun p=>p.1.symm ▸ zero d a da)⟩,
    fun d dd a da v=>value d dd a da v⟩

#print axioms section_reader_exists
end UltimateL.HODSeat.RelativeDegree
