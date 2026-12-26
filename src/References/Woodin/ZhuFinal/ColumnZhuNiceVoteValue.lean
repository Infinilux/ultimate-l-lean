import ColumnZhuRankNiceName

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include CM
set_option maxHeartbeats 3200000

set_predicate ZhuCheckValueLaw / zhu_check_value_law_m (A B F W x) in M satisfies zhu_check_value_law_read :=
  ⟪x ∈ A → ∀ s ∈ B,rd_entry0_sat_l(x,s,F) → ∀ v,rd_entry0_sat_l(s,v,W) → v = x⟫

/-- Actual recursion valuation of every old check row, in a true
background set model. Internal membership induction is sufficient;
no external WF of a raw cofinal ultrapower or ZFC rank model is used. -/
theorem zhu_check_value_actual
    {A a B F S K R C W : M.Domain}
    (tr : M.TransitiveSet A) (checks : ZhuCheckRows A a B F) (aK : M.mem a K)
    (bs : M.MemberSubset B S)
    (edges : Nv_edges_d K S R) (ev : Wc_map_d S R C W)
    {x s v : M.Domain} (xA : M.mem x A) (xs : Rd_entry_d x s F) (sv : Rd_entry_d s v W) : v=x := by
  let ρ : Env M 4 := ⟨fun i=>[A,B,F,W].get i,fun _=>A⟩
  let φ : UnarySchema 4 := {code := closedₛ zhu_check_value_law_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest}
  have read t : φ.denote ρ t↔
      (M.mem t A→∀ s,M.mem s B→Rd_entry_d t s F→∀ v,Rd_entry_d s v W→v=t) := by
    have eq (a b : M.Domain) : (∀ z,M.mem z a↔M.mem z b)↔a=b :=
      ⟨Z.1.eq_of_same_members a b,fun h=>h ▸ fun _=>Iff.rfl⟩
    simp [φ,schema_eval,zhu_check_value_law_read Z.1,ZhuCheckValueLaw,ρ,Env.push,fin_cases,
      Definitional.Term.newest,eq]

  apply (read x).mp (ZF.mem_ind_l M Z I φ ρ ?_ x) xA s (checks.1.bound_l xs).2 xs v sv
  intro x ih
  apply (read x).mpr
  intro xA s sB xs v sv
  obtain ⟨r₁,r₂⟩ := checks.2 x xA s sB xs
  apply Z.1.eq_of_same_members
  intro z
  rw [(ev.graph_l.2 _ _ sv).2.2 z]
  constructor
  · rintro ⟨u,uS,us,uz⟩
    obtain ⟨_,_,b,bK,⟨p,pp,ps⟩⟩ := (edges.read u s).mp us
    obtain ⟨y,yx,t,tB,yt,pp'⟩ := r₁ p ps
    obtain ⟨rfl,_⟩ := kpair_injective_l M pp pp'
    exact ((read y).mp (ih y yx) (tr x xA y yx) u tB yt z uz).symm ▸ yx
  · intro zx
    obtain ⟨u,uB,zu⟩ := checks.1.2.1 z (tr x xA z zx)
    obtain ⟨p,ps,pp⟩ := r₂ z zx u uB zu
    obtain ⟨z',_,uz'⟩ := ev.function.2.1 u (bs u uB)
    have eq := (read z).mp (ih z zx) (tr x xA z zx) u uB zu z' uz'
    exact ⟨u,bs u uB,(edges.read u s).mpr ⟨bs u uB,bs s sB,a,aK,p,pp,ps⟩,eq ▸ uz'⟩

/-- Exact ordinary set-forcing valuation of the literal old nice name.
The actual H=K can be externally generic only over its old ground; this
proof uses genuine Nv_value in the ambient model, not ModelsZFC on
the captured rank. -/
theorem zhu_nice_vote_value_actual
    {Q a A P V B F τ S K y : M.Domain}
    (tr : M.TransitiveSet A) (pA : M.MemberSubset P A)
    (frame : ZhuNiceVoteFrame Q a A P V B F τ S)
    (aK : M.mem a K) (kQ : M.MemberSubset K Q)
    (read : ∀ p,M.mem p y↔M.mem p P∧∃ b,M.mem b K∧Rd_entry_d p b V) :
    Nv_value_d K S τ y := by
  obtain ⟨checks,_,nice,supp⟩ := frame
  have bs := supp.2.1
  have τS := supp.2.2
  obtain ⟨R,C,W,edges,ev⟩ := nv_eval_exists_l Z K S
  obtain ⟨v,_,tv⟩ := ev.function.2.1 τ τS
  have eq : v=y := by
    apply Z.1.eq_of_same_members
    intro z
    rw [(ev.graph_l.2 _ _ tv).2.2 z,read z]
    constructor
    · rintro ⟨s,sS,st,sz⟩
      obtain ⟨_,_,b,bK,⟨q,qp,qτ⟩⟩ := (edges.read s τ).mp st
      obtain ⟨p,pP,b',bQ,s',sB,pb,ps,qp'⟩ := nice.1 q qτ
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M qp qp'
      have ez := zhu_check_value_actual CM tr checks aK bs edges ev (pA p pP) ps sz
      exact ez.symm ▸ ⟨pP,b,bK,pb⟩
    · rintro ⟨zP,b,bK,zb⟩
      obtain ⟨s,sB,zs⟩ := checks.1.2.1 z (pA z zP)
      obtain ⟨q,qτ,qp⟩ := nice.2 z zP b (kQ b bK) s sB ⟨zb,zs⟩
      obtain ⟨v,vC,sv⟩ := ev.function.2.1 s (bs s sB)
      have ez := zhu_check_value_actual CM tr checks aK bs edges ev (pA z zP) zs sv
      exact ⟨s,bs s sB,(edges.read s τ).mpr ⟨bs s sB,τS,b,bK,q,qp,qτ⟩,ez ▸ sv⟩
  exact ⟨τS,R,C,W,edges,ev,eq ▸ tv⟩

#print axioms zhu_check_value_actual
#print axioms zhu_nice_vote_value_actual
end UltimateL.RouteCol
