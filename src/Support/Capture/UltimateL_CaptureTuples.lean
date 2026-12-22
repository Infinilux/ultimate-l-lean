import UltimateL_CaptureLocal

/-!
# Elementarity for internally finite tuples

An external elementary subset X represented by an actual set in M
contains every internally finite tuple of its elements present in the
ambient rank. This is induction in M with parameter X; the internal
natural numbers need not be well founded externally.
-/
namespace UltimateL.CaptureModel
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Stationary
open UltimateL.Prelim

universe u
variable {M : Structure.{u}} {r : M.Domain → M.Domain → Prop}
    {n m k : Nat} {A X Y U x y z ω κ W R G B T D : M.Domain}



variable {θ F : M.Domain}

private def addForm : Form 3 :=
  let φ : Form 4 := .mem 0 1
  let ψ : Form 4 := .disj (.mem 0 2) (.eq 0 3)
  .neg (.ex (.neg (.conj (.neg (.conj φ (.neg ψ))) (.neg (.conj ψ (.neg φ))))))

private theorem addForm_sat (tr : M.TransitiveSet A)
    (xa : M.mem x A) (ya : M.mem y A) (za : M.mem z A) :
    Sat M r A addForm (push z (push x (fun _ => y))) ↔
    ∀ t, M.mem t z ↔ M.mem t x ∨ t = y := by
  have h : Sat M r A addForm (push z (push x (fun _ => y))) ↔
      ∀ t, M.mem t A → (M.mem t z ↔ M.mem t x ∨ t = y) := by
    simp only [addForm,Sat,sat_disj,push_zero]
    constructor
    · intro h t ta
      have hit := Classical.byContradiction fun cant => h ⟨t,ta,cant⟩
      exact ⟨fun hz => Classical.byContradiction fun no => hit.1 ⟨hz,no⟩,
        fun ht => Classical.byContradiction fun no => hit.2 ⟨ht,no⟩⟩
    · rintro h ⟨t,ta,no⟩
      exact no ⟨fun p => p.2 ((h t ta).mp p.1),fun p => p.2 ((h t ta).mpr p.1)⟩
  refine h.trans ⟨fun k t => ⟨fun tz => (k _ (tr z za _ tz)).mp tz,?_⟩,fun k t _ => k t⟩
  rintro (tx|rfl)
  · exact (k _ (tr x xa _ tx)).mpr (.inl tx)
  · exact (k _ ya).mpr (.inr rfl)

theorem adjoin_mem (he : Extensional M) (e : Elem M r A X)
    (tr : M.TransitiveSet A) (xx : M.mem x X) (yx : M.mem y X)
    (za : M.mem z A) (add : ∀ t, M.mem t z ↔ M.mem t x ∨ t = y) :
    M.mem z X := by
  have read {w : M.Domain} (wa : M.mem w A) := addForm_sat (r := r) tr (e.1 _ xx) (e.1 _ yx) wa
  refine mem_of_definable e ⟨2,addForm,push x (fun _ => y),push_mem xx (fun _ => yx),
    za,(read za).mpr add,?_⟩
  intro w wa sat
  exact he.eq_of_spec_l ((read wa).mp sat) add

private theorem empty_mem (he : Extensional M) (e : Elem M r A X)
    (tr : M.TransitiveSet A) (xa : M.mem x A) (empty : ∀ t, ¬M.mem t x) : M.mem x X :=
  finite_mem he e tr xa (fun i : Fin 0 => i.elim0) (fun i => i.elim0)
    (fun _ => ⟨fun h => (empty _ h).elim,fun ⟨i,_⟩ => i.elim0⟩)

variable (Z : M.Models ZF)
local notation "K" => ZF.modelsKP Z
local notation "I₀" => kp_pair_l (ZF.modelsKP Z)
variable (hw : M.IsOmega ω) (rank : V_d (kp_pair_l (ZF.modelsKP Z)) θ A)
    (e : Elem M r A X)
include Z hw rank e

theorem natural_mem (wo : M.mem x ω) (xa : M.mem x A) : M.mem x X := by
  have tr := v_transitive_l I₀ rank
  let P := fun y => M.mem y A → M.mem y X
  apply hw.induction P _ _ _ x wo xa
  · obtainₛ B, b := ⟪y ∈ ω | y ∈ A → y ∈ X⟫ using I₀
    exact ⟨B,b⟩
  · intro o empty oa
    exact empty_mem Z.1 e tr oa empty
  · intro a _ ih b succ ba
    have ax := ih (tr b ba a ((succ a).mpr (Or.inr fun _ => Iff.rfl)))
    apply adjoin_mem Z.1 e tr ax ax ba
    intro y
    exact (succ y).trans (or_congr Iff.rfl
      ⟨fun h => Z.1.eq_of_same_members y a h,fun h => h ▸ fun _ => Iff.rfl⟩)

theorem internal_tuple_mem {s l : M.Domain}
    (sa : M.mem s A) (lw : M.mem l ω) (fn : M.IsSetFunctionFromTo I₀ s l X) :
    M.mem s X := by
  have tr := v_transitive_l I₀ rank
  let P := fun b => ∀ h, M.mem h A → M.IsSetFunctionFromTo I₀ h b X → M.mem h X
  apply hw.induction P _ _ _ l lw s sa fn
  · obtainₛ B, b := ⟪i ∈ ω | ∀ h ∈ A, Formula.satisfies_isFunctionFromTo_iff(h,i,X) → h ∈ X⟫ using I₀
    exact ⟨B,b⟩
  · intro o empty h ha fh
    apply empty_mem Z.1 e tr ha
    intro p ph
    obtain ⟨x,y,hp⟩ := fh.1.1 p ph
    exact empty x (fh.input_mem_of_pairMember ⟨p,hp,ph⟩)
  · intro i iw ih b succ h ha fh
    have ib := (succ i).mpr (Or.inr fun _ => Iff.rfl)
    obtain ⟨v,vx,p,hp,ph⟩ := fh.2.2 i ib
    have pa := tr h ha p ph
    have ia : M.mem i A := by
      obtain ⟨t,u,ht,_,pp⟩ := hp
      exact tr t (tr p pa t ((pp t).mpr (Or.inl rfl))) i ((ht i).mpr rfl)
    have ix := natural_mem Z hw rank e iw ia
    have px := (localClosure_of_elem K tr e).2 i ix v vx |>.1 p pa hp
    obtain ⟨g,hg⟩ := ZF.exists_restriction Z I₀ h i
    have dom (x : M.Domain) (xi : M.mem x i) : ∃ y, M.mem y X ∧ M.PairMember I₀ x y g := by
      obtain ⟨y,yx,xy⟩ := fh.2.2 _ ((succ _).mpr (.inl xi))
      exact ⟨y,yx,(hg.2 _ _).mpr ⟨xi,xy⟩⟩
    have fg : M.IsSetFunctionFromTo I₀ g i X := by
      refine ⟨⟨hg.1,fun x y z a b => fh.1.2 x y z ((hg.2 _ _).mp a).2
        ((hg.2 _ _).mp b).2⟩,?_,dom⟩
      intro x
      exact ⟨fun xi => (dom _ xi).elim fun y h => ⟨y,h.2⟩,
        fun ⟨_,xy⟩ => ((hg.2 _ _).mp xy).1⟩
    have gx := ih g (ZF.v_restriction_mem_l I₀ Z rank ha hg) fg
    apply adjoin_mem Z.1 e tr gx px ha
    intro q
    constructor
    · intro qh
      obtain ⟨x,y,hq⟩ := fh.1.1 q qh
      have xy : M.PairMember I₀ x y h := ⟨q,hq,qh⟩
      rcases (succ x).mp (fh.input_mem_of_pairMember xy) with xi|xi
      · obtain ⟨p',hp',pg⟩ := (hg.2 _ _).mpr ⟨xi,xy⟩
        exact .inl (((I₀).unique hp' hq) ▸ pg)
      · have eq := Z.1.eq_of_same_members x i xi
        subst x
        have yv := fh.1.2 i y v xy ⟨p,hp,ph⟩
        subst y
        exact .inr ((I₀).unique hq hp)
    · rintro (qg|rfl)
      · obtain ⟨x,y,hq⟩ := hg.1 q qg
        obtain ⟨p',hp',ph'⟩ := ((hg.2 _ _).mp ⟨q,hq,qg⟩).2
        exact ((I₀).unique hp' hq) ▸ ph'
      · exact ph

theorem closed_trace_internal {S J : M.Domain} (fx : M.mem F X)
    (fn : M.IsSetFunctionFromTo (kp_pair_l K) F S B) (tj : Trace M X B J) :
    Fs_closed_d (kp_pair_l K) ω F J := by
  have tr := v_transitive_l I₀ rank
  intro n s x hn hs edge
  have sA : M.mem s A := by
    obtain ⟨p,⟨t,_,ht,_,pp⟩,pg⟩ := edge
    exact tr _ (tr p (tr F (e.1 _ fx) p pg) _ ((pp t).mpr (Or.inl rfl))) _ ((ht _).mpr rfl)
  have sx := internal_tuple_mem Z hw rank e sA hn (hs.mono_target_l _ tj.left)
  exact (tj _).mpr ⟨graph_value_mem K e tr sx fx fn.1 edge, fn.output_mem_of_pairMember edge⟩


end UltimateL.CaptureModel
