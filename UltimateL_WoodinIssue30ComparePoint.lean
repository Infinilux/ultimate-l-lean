import UltimateL_WoodinIssue30CommonSupport
/-!
# Steel 6.6: one common selected refinement for the two atomic tests

Two equal markers ask for equality; distinct markers ask for membership.
The choice of tags only selects between the ordinary two first-order
atoms. A positive comparison is turned into an actual common condition
in X and in the trace-selected filter.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Steel67
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open FiniteShell
universe u v
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w χ H Λ θ A U X Y T G δ ε V W P R : M.Domain}

variable {N : Structure.{v}} {Φ : List Lr_formula} {π : N.Domain → M.Domain}

variable {B D L J b t γ η a d f g : M.Domain}


section
variable (ext : Extensional M)
set_predicate Verdict / verdict_m (i j x y) in M using ext :=
  ⟪(Formula.satisfies_extensionalEq_iff_eq(i,j) ∧ Formula.satisfies_extensionalEq_iff_eq(x,y)) ∨
    (¬ Formula.satisfies_extensionalEq_iff_eq(i,j) ∧ x ∈ y)⟫

set_predicate Eval / eval_m (U f z x) in M using ext :=
  ⟪∃ t, Sp_inter_d(U,z,t) ∧ Rd_entry_d(t,x,f)⟫

set_predicate At / at_m (i j U W f g d) in M using ext :=
  ⟪∀ z ∈ d, ∃ x y, Eval(U,f,z,x) ∧ Eval(W,g,z,y) ∧ Verdict(i,j,x,y)⟫
end

set_predicate Pass / pass_m (w R i j U W a d f g z) in M using I,Z.1 :=
  ⟪z ⊆ R ∧ Formula.satisfies_cardinalLessOrEqual_iff(z,w) ∧
    (∃ s ∈ a, Sp_inter_d(U,z,s)) ∧ (∃ t ∈ d, Sp_inter_d(W,z,t)) ∧
    ∃ x y, Eval(U,f,z,x) ∧ Eval(W,g,z,y) ∧ Verdict(i,j,x,y)⟫

set_predicate Window / window_m (w R i j U W a d f g P) in M using C :=
  ⟪∀ z, z ∈ P ↔ Pass(w,R,i,j,U,W,a,d,f,g,z)⟫

noncomputable def window : UnarySchema 10 :=
  ⟨closedₛ window_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)
    (.bound 7) (.bound 8) (.bound 9) (.bound 10) .newest⟩

noncomputable def filterQuestions := asks miss ++ asks support ++ asks bounds ++ asks window

variable {C} {i j x y : M.Domain}

theorem MapOn.window_in (map : MapOn X Φ π) (q : ∀ r ∈ asks window, r ∈ Φ)
    (wx : M.mem w X) (rx : M.mem R X) (ix : M.mem i X) (jx : M.mem j X)
    (ux : M.mem U X) (vx : M.mem W X) (ax : M.mem a X) (dx : M.mem d X)
    (fx : M.mem f X) (gx : M.mem g X) :
    ∃ P, M.mem P X ∧ Window C w R i j U W a d f g P := by
  let ρ : Env M 10 := ⟨fun n => [w,R,i,j,U,W,a,d,f,g].get n,fun _ => w⟩
  have inside : ∀ n, M.mem (ρ.bound n) X :=
    Fin.cases wx (Fin.cases rx (Fin.cases ix (Fin.cases jx (Fin.cases ux
      (Fin.cases vx (Fin.cases ax (Fin.cases dx (Fin.cases fx (Fin.cases gx (fun n => n.elim0))))))))))
  refine map.exists_in window q ρ inside w wx _ ?_ ?_
  · intro P
    simp only [window,schema_eval,window_sat_l C];rfl
  · obtainₛ P, spec := ⟪z ∈ 𝒫(R) | Pass(w,R,i,j,U,W,a,d,f,g,z)⟫ using I
    exact ⟨P,fun z => (spec z).trans ⟨And.right,fun h => ⟨h.1,h⟩⟩⟩

theorem Selected.trace (sel : Selected C w V X a) (un : M.IsUnionOf U a) :
    ∃ t, M.mem t a ∧ Sp_inter_d U X t := by
  obtain ⟨_,_,U',t,un',hit,ta⟩ := sel
  obtain rfl := un'.eq Z.1 un
  exact ⟨t,ta,hit⟩


namespace Prepared
variable (p : Prepared C w Λ V θ H b χ L B X)
include p

set_option maxHeartbeats 1150000 in
theorem refine_atom (map : MapOn X Φ π) (q : ∀ r ∈ filterQuestions, r ∈ Φ)
    (ha : Selected C w V X a) (hd : Selected C w V X d)
    (ua : M.IsUnionOf U a) (ud : M.IsUnionOf W d)
    (fx : M.mem f X) (gx : M.mem g X) (ix : M.mem i X) (jx : M.mem j X)
    (ev : Eval (M:=M) U f X x) (ev' : Eval (M:=M) W g X y) (test : Verdict (M:=M) i j x y) :
    ∃ P, Selected C w V X P ∧ Ft_le_d (M:=M) P a ∧ Ft_le_d (M:=M) P d ∧
      At (M:=M) i j U W f g P := by
  have qm : ∀ r ∈ asks miss, r ∈ Φ := fun r h => q r (by simp [filterQuestions,h])
  have qs : ∀ r ∈ asks support, r ∈ Φ := fun r h => q r (by simp [filterQuestions,h])
  have qb : ∀ r ∈ asks bounds, r ∈ Φ := fun r h => q r (by simp [filterQuestions,h])
  have qw : ∀ r ∈ asks window, r ∈ Φ := fun r h => q r (by simp [filterQuestions,h])
  have ux := map.support_mem qs Z.1 ha.1 ua
  have vx := map.support_mem qs Z.1 hd.1 ud
  have uv := ft_support_rank_l I Z p.rank ha.2.1.1.1 ua
  have wv := ft_support_rank_l I Z p.rank hd.2.1.1.1 ud
  obtain ⟨γ,R,_,_,_,rv,rx,ur,wr⟩ := p.common_rank map qb ux vx uv wv
  obtain ⟨P,px,rule⟩ := map.window_in (C:=C) qw p.numbers.1 rx ix jx ux vx ha.1 hd.1 fx gx
  obtain ⟨t,rt⟩ := sp_inter_exists_l k R X
  obtain ⟨s,sa,st⟩ := ha.trace ua
  obtain ⟨l,ld,lt⟩ := hd.trace ud
  have tx : M.MemberSubset t X := fun z h => ((rt z).mp h).1
  obtainₛ j₀, inj := ⟪t ↪ X⟫ using I via tx
  obtain ⟨k₀,ki⟩ := p.point.2.1
  have tp : M.mem t P := by
    obtain ⟨s',st',es'⟩ := ev
    obtain ⟨l',lt',el'⟩ := ev'
    exact (rule t).mpr ⟨fun z h => ((rt z).mp h).2,ZF.exists_compositionInjection Z I inj ki,
      ⟨s,sa,rt.restrict_l ur st⟩,⟨l,ld,rt.restrict_l wr lt⟩,
      x,y,⟨s',rt.restrict_l ur st',es'⟩,⟨l',rt.restrict_l wr lt',el'⟩,test⟩
  obtain ⟨chosen,un⟩ := p.selects map qm rv rx px (by
    intro z zp
    have ok := (rule z).mp zp
    exact ⟨ok.1,ok.2.1⟩) rt tp
  exact ⟨P,chosen,⟨R,U,un,ua,ur,fun z h => ((rule z).mp h).2.2.1⟩,
    ⟨R,W,un,ud,wr,fun z h => ((rule z).mp h).2.2.2.1⟩,fun z h => ((rule z).mp h).2.2.2.2⟩

theorem filter_directed (map : MapOn X Φ π) (q : ∀ r ∈ filterQuestions, r ∈ Φ)
    (ha : Selected C w V X a) (hd : Selected C w V X d) :
    ∃ P, Selected C w V X P ∧ Ft_le_d (M:=M) P a ∧ Ft_le_d (M:=M) P d := by
  obtain ⟨U,t,ua,tr,ta⟩ := ha.2.2
  obtain ⟨W,s,ud,sr,sd⟩ := hd.2.2
  have wx := p.numbers.1
  obtain ⟨f,fx,_,ev⟩ := p.constant ha.1 ha.2.1.1.1 wx
  obtain ⟨g,gx,_,ev'⟩ := p.constant hd.1 hd.2.1.1.1 wx
  obtain ⟨P,ch,pa,pd,_⟩ := p.refine_atom map q ha hd ua ud fx gx wx wx
    ⟨t,tr,ev t ta⟩ ⟨s,sr,ev' s sd⟩ (.inl ⟨rfl,rfl⟩)
  exact ⟨P,ch,pa,pd⟩

end Prepared

#print axioms Prepared.refine_atom
#print axioms Prepared.filter_directed
end UltimateL.Intro.WeakCollapse.Steel66
