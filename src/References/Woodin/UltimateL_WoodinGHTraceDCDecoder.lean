import UltimateL_WoodinGHTraceOmegaSeed

/-! Every serial relation over a relative Jensen class can be refined to
a deterministic transition once a finite seed parameter is supplied.
Minimize the ordinal code only *after* fixing that finite parameter. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Pmax
open UltimateL.Sealing LargeCardinal Internal UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded
variable {N M : Structure.{0}} (W : N.Models ZF) (C : M.Models ZFC) (e : FullMap N M)
local_alias "k" => ZF.modelsKP W
local_alias "I" => kp_pair_l k
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R X Y B : N.Domain}

set_predicate GhControl / ghControl_m (D x s y) in N :=
  ⟪∃ p, kpair0_sat_l(p,x,s) ∧ rd_entry0_sat_l(p,y,D)⟫

set_predicate GhTransitionCode / ghTransitionCode_m (S X T x s q y) in N using W, W.1, I :=
  ⟪y ∈ X ∧ rd_entry0_sat_l(x,y,T) ∧ ∃ p, kpair0_sat_l(p,S,s) ∧ ob_eval_sat_l(q,p,y)⟫

set_predicate GhTransitionAt / ghTransitionAt_m (S X T x s q) in N using W, W.1, I :=
  ⟪∃ y, GhTransitionCode(S,X,T,x,s,q,y)⟫

set_predicate GhFirstTransition / ghFirstTransition_m (S X T x s y) in N using W, W.1, I :=
  ⟪∃ q, Formula.satisfies_isOrdinal_iff(q) ∧ GhTransitionCode(S,X,T,x,s,q,y) ∧
    ∀ i ∈ q, ¬ GhTransitionAt(S,X,T,x,s,i)⟫

variable {S T L x s a b : N.Domain}

theorem gh_first_transition_unique
    (h : GhFirstTransition W S X T x s a) (g : GhFirstTransition W S X T x s b) : a = b := by
  obtain ⟨q,qo,ha,mq⟩ := h
  obtain ⟨p,po,hb,mp⟩ := g
  rcases KP.ordinal_trichotomy_l k qo po with rfl|qp|pq
  · obtain ⟨_,_,z,zp,za⟩ := ha
    obtain ⟨_,_,u,up,ub⟩ := hb
    obtain rfl := I.unique zp up
    exact ob_eval_unique_l I W za ub
  · exact (mp q qp ⟨a,ha⟩).elim
  · exact (mq p pq ⟨b,hb⟩).elim

theorem gh_first_transition_exists (hw : N.IsOmega w)
    (tr : N.TransitiveSet S) (all : ∀ y, La_d S y)
    (space : Fseq_space_d I w S L) (ax : N.mem a X) (xa : Rd_entry_d x a T) :
    ∃ s, N.mem s L ∧ ∃ y, GhFirstTransition W S X T x s y := by
  have ha : Op_d S a := ha_oa_l (la_hereditary_l W (hp_transitive_parameter_l W tr) (all a))
  obtain ⟨n,s,p,nw,sf,ps,pa⟩ := (op_statement_l W hw).mp ha
  obtain ⟨q,qa⟩ := (ob_code_l I W).mp pa
  have oq := qa.elim (fun _ h => od_eval_ordinal_l I W h.1)
  let φ : UnarySchema 5 := ⟨closedₛ ghTransitionAt_m (.bound 1) (.bound 2)
    (.bound 3) (.bound 4) (.bound 5) .newest⟩
  let ρ : Env N 5 := ⟨fun i => [S,X,T,x,s].get i,fun _ => S⟩
  have read i : φ.denote ρ i ↔ GhTransitionAt W S X T x s i := by
    simp only [schema_eval,φ,ghTransitionAt_sat_l W]
    rfl
  obtain ⟨i,io,yes,least⟩ := ZF.ordinal_min_l W φ ρ oq ((read q).mpr ⟨a,ax,xa,p,ps,qa⟩)
  obtain ⟨y,code⟩ := (read i).mp yes
  exact ⟨s,(space s).mpr ⟨n,nw,sf⟩,y,i,io,code,fun j ji h => least j ji ((read j).mpr h)⟩

structure GhControlled (X T L D : N.Domain) : Prop where
  serial : ∀ x, N.mem x X → ∃ s, N.mem s L ∧ ∃ y, GhControl (N:=N) D x s y
  sound : ∀ x s y, GhControl (N:=N) D x s y → N.mem y X ∧ Rd_entry_d x y T
  unique : ∀ x s y z, GhControl (N:=N) D x s y → GhControl (N:=N) D x s z → y = z

set_option maxHeartbeats 900000 in
theorem gh_controlled_relation (hw : N.IsOmega w)
    (tr : N.TransitiveSet S) (all : ∀ y, La_d S y)
    (space : Fseq_space_d I w S L)
    (next : ∀ x, N.mem x X → ∃ y, N.mem y X ∧ Rd_entry_d x y T) :
    ∃ D, GhControlled (N:=N) X T L D := by
  obtainₛ Y,prod := ⟪X × L⟫ using I
  obtainₛ B,box' := ⟪Y × X⟫ using I
  obtainₛ D,read := ⟪z ∈ B | ∃ p x s y, kpair0_sat_l(z,p,y) ∧
    kpair0_sat_l(p,x,s) ∧ GhFirstTransition(S,X,T,x,s,y)⟫ using I
  have step x s y (h : GhControl (N:=N) D x s y) : GhFirstTransition W S X T x s y := by
    obtain ⟨p,px,z,zy,zd⟩ := h
    obtain ⟨_,_,_,_,_,zy',px',hit⟩ := (read z).mp zd
    obtain ⟨rfl,rfl⟩ := I.injective zy zy'
    obtain ⟨rfl,rfl⟩ := I.injective px px'
    exact hit
  refine ⟨D,?_,?_,fun x s y z h h' => gh_first_transition_unique W (step x s y h) (step x s z h')⟩
  · intro x xx
    obtain ⟨a,ax,xa⟩ := next x xx
    obtain ⟨s,sl,y,hit⟩ := gh_first_transition_exists W hw tr all space ax xa
    have yx : N.mem y X := by
      obtain ⟨_,_,code,_⟩ := hit
      exact code.1
    obtain ⟨p,px⟩ := I.total x s
    obtain ⟨z,zy⟩ := I.total p y
    have zb := (box' z).mpr ⟨p,(prod p).mpr ⟨x,xx,s,sl,px⟩,y,yx,zy⟩
    exact ⟨s,sl,y,p,px,z,zy,(read z).mpr ⟨zb,p,x,s,y,zy,px,hit⟩⟩
  · intro x s y h
    obtain ⟨_,_,⟨yx,xy,_⟩,_⟩ := step x s y h
    exact ⟨yx,xy⟩

#print axioms gh_controlled_relation
end UltimateL.Intro.RankMarker
