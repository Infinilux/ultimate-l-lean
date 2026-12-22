import UltimateL_CaptureComplete
import YesMetaZFC.Model.SetTheory.Internal.UniversalClosure
import YesMetaZFC.Model.SetTheory.Internal.DefinableInterpretation
import YesMetaZFC.Model.SetTheory.Internal.SeparationHull

namespace UltimateL.CaptureModel

open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open UltimateL.Prelim

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    {ω A W c R E n F r i j b d y z f g q t l m G S B X Y T : M.Domain}
local notation "rd(" W ")" => (fun x y => Rd_entry_d x y W)

/-- Append a fixed formula to a program of arbitrary internal length. -/
theorem append_form (Z : M.Models ZF) (hw : M.IsOmega ω) (rank : M.TransitiveSet A)
    (pred : Spred_d I c A W R) (space : M.IsFunctionSpace I E ω A)
    (prog : Sfm_d I ω n F) {a : Nat} (φ : Form a) (v : Fin a → M.Domain)
    (bw : M.mem b ω) (vb : ∀ i, M.mem (v i) b) :
    ∃ m G r, Sbuild_d I ω n F m G r ∧
      ∀ f, M.mem f E → ∀ x : Fin a → M.Domain, (∀ i, M.PairMember I (v i) (x i) f) →
        (Ssat_d I A R E G m r f ↔ Sat M rd(W) A φ x) := by
  obtain ⟨m,G,r,build,sat⟩ := sfm_template_l I Z hw prog φ.compile φ.compile_closed v bw vb
  refine ⟨m,G,r,build,fun f fe x hx => ?_⟩
  obtain ⟨u,ua⟩ := pred.1.2.1
  let ρ : Env (smdl_structure_l I (R := R) pred.1.2.1) a :=
    ⟨fun i => ⟨x i,((space f).mp fe).output_mem_of_pairMember (hx i)⟩,fun _ => ⟨u,ua⟩⟩
  exact (sat A R pred.1.2.1 E space f fe ρ hx).trans
    (Form.compile_sat I pred (ZF.modelsKP Z) rank φ ρ)

private def succForm : Form 2 :=
  let φ : Form 3 := .mem 0 1
  let ψ : Form 3 := .disj (.mem 0 2) (.eq 0 2)
  .neg (.ex (.neg (.conj (.neg (.conj φ (.neg ψ))) (.neg (.conj ψ (.neg φ))))))

private theorem succ_read (tr : M.TransitiveSet A)
    (xa : M.mem y A) (za : M.mem z A) :
    Sat M rd(W) A succForm (push z (fun _ => y)) ↔
    ∀ t, M.mem t z ↔ M.mem t y ∨ t = y := by
  have h : Sat M rd(W) A succForm (push z (fun _ => y)) ↔
      ∀ t, M.mem t A → (M.mem t z ↔ M.mem t y ∨ t = y) := by
    simp only [succForm,Sat,sat_disj,push_zero]
    constructor
    · intro h t ta
      have hit := Classical.byContradiction fun cant => h ⟨t,ta,cant⟩
      exact ⟨fun hz => Classical.byContradiction fun no => hit.1 ⟨hz,no⟩,
        fun ht => Classical.byContradiction fun no => hit.2 ⟨ht,no⟩⟩
    · rintro h ⟨t,ta,no⟩
      exact no ⟨fun p => p.2 ((h t ta).mp p.1),fun p => p.2 ((h t ta).mpr p.1)⟩
  refine h.trans ⟨fun k t => ⟨fun tz => (k _ (tr z za _ tz)).mp tz,?_⟩,fun k t _ => k t⟩
  rintro (tx|rfl)
  · exact (k _ (tr y xa _ tx)).mpr (.inl tx)
  · exact (k _ xa).mpr (.inr rfl)

set_predicate NumberTest / numberTestCode (ω A R E k) in M using I :=
  ⟪∀ i ∈ ω, ∀ n F, Sfm_d(ω,n,F) → ∃ m G r,
    Sfm_d(ω,m,G) ∧ Formula.satisfies_isRestriction_iff(F,G,n) ∧ n ⊆ m ∧ r ∈ m ∧
    ∀ f ∈ E, ∀ y, Formula.satisfies_orderedPairMem_iff(i,y,f) →
      (Ssat_d(A,R,E,G,m,r,f) ↔ Formula.satisfies_extensionalEq_iff_eq(y,k))⟫

/-- Every natural of M has its own literal test. The program is not
required to have standard length. -/
theorem number_test (Z : M.Models ZF) (hw : M.IsOmega ω) (wa : Sub M ω A)
    (tr : M.TransitiveSet A) (pred : Spred_d I c A W R)
    (space : M.IsFunctionSpace I E ω A) {k : M.Domain} (kw : M.mem k ω) :
    NumberTest I ω A R E k := by
  apply hw.induction (NumberTest I ω A R E) _ _ _ k kw
  · obtainₛ B, h := ⟪x ∈ ω | NumberTest(ω,A,R,E,x)⟫ using I
    exact ⟨B,h⟩
  · intro o empty i iw n F prog
    obtain ⟨s,succ,sw⟩ := hw.1.2 i iw
    obtain ⟨m,G,r,add,read⟩ := append_form I Z hw tr pred space prog
      (.neg (.ex (.mem 0 1)) : Form 1) (fun _ => i) sw (fun _ => succ.predecessor_mem)
    refine ⟨m,G,r,add.program,add.cut,add.span,add.root,fun f fe y iy => ?_⟩
    have ya := ((space f).mp fe).output_mem_of_pairMember iy
    refine (read f fe (fun _ => y) (fun _ => iy)).trans ?_
    simp only [Sat]
    exact ⟨fun h => Z.1.eq_of_same_members y o fun x =>
      ⟨fun xy => (h ⟨x,tr y ya x xy,xy⟩).elim,fun xo => (empty x xo).elim⟩,
      by rintro rfl ⟨x,_,xo⟩; exact empty x xo⟩
  · intro k kw ih a step i iw n F prog
    obtain ⟨j,ij,jw⟩ := hw.1.2 i iw
    obtain ⟨s,js,sw⟩ := hw.1.2 j jw
    have diff : i ≠ j := fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) j (eq ▸ ij.predecessor_mem)
    obtain ⟨l,H,t,hH,cut,span,root,prev⟩ := ih j jw n F prog
    have pre : Sbuild_d I ω n F l H t := ⟨hH,cut,span,root⟩
    obtain ⟨u,J,p,add,read⟩ := append_form I Z hw tr pred space hH succForm
      (push i (fun _ => j)) sw (push_mem ((js i).mpr (.inl ij.predecessor_mem))
        (fun _ => js.predecessor_mem))
    obtain ⟨v,L,r,both,val⟩ := sfm_and_l I Z hw add.program (add.span t root) add.root
    obtain ⟨m,G,o,last,sat⟩ := sfm_ex_l I Z hw both.program jw both.root
    have out := ((pre.comp I add).comp I both).comp I last
    refine ⟨m,G,o,out.program,out.cut,out.span,out.root,fun f fe y iy => ?_⟩
    have fn := (space f).mp fe
    have ya := fn.output_mem_of_pairMember iy
    have check {z g} (za : M.mem z A) (upd : Senv_update_d I f j z g) :
        Ssat_d I A R E L v r g ↔ z = k ∧ ∀ x, M.mem x y ↔ M.mem x z ∨ x = z := by
      have ge := (space g).mpr (upd.function_l I fn jw za)
      have jz := (upd.2 j z).mpr (.inl ⟨rfl,rfl⟩)
      have iy' := (upd.2 i y).mpr (.inr ⟨diff,iy⟩)
      have args : ∀ l, M.PairMember I (push i (fun _ : Fin 1 => j) l)
          (push y (fun _ => z) l) g := Fin.cases iy' (fun _ => jz)
      exact (val _ _ _ g ge).trans (and_congr
        ((add.sat_l I Z hH root _ _ _ g).symm.trans (prev g ge z jz))
        ((read g ge _ args).trans (succ_read tr za ya)))
    have spec (x) : M.mem x a ↔ M.mem x k ∨ x = k := (step x).trans
      (or_congr Iff.rfl ⟨Z.1.eq_of_same_members x k,fun eq => eq ▸ fun _ => Iff.rfl⟩)
    rw [sat _ _ _ f fe]
    constructor
    · rintro ⟨z,g,za,upd,h⟩
      obtain ⟨rfl,eq⟩ := (check za upd).mp h
      exact Z.1.eq_of_spec_l eq spec
    · intro eq
      obtain ⟨g,upd,_⟩ := senv_update_exists_l I Z fn jw (wa k kw)
      exact ⟨k,g,wa k kw,upd,(check (wa k kw) upd).mpr ⟨rfl,eq.symm ▸ spec⟩⟩


/-- Direct coordinate lookup in an object tuple. The literal k need
not be an external numeral; it is used as an index and as a variable. -/
theorem append_lookup (Z : M.Models ZF) (hw : M.IsOmega ω) (wa : Sub M ω A)
    (tr : M.TransitiveSet A) (pred : Spred_d (kp_pair_l (ZF.modelsKP Z)) c A W R)
    (space : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E ω A)
    (prog : Sfm_d (kp_pair_l (ZF.modelsKP Z)) ω n F) {k : M.Domain} (kw : M.mem k ω)
    (iw : M.mem i ω) :
    ∃ m G r, Sbuild_d (kp_pair_l (ZF.modelsKP Z)) ω n F m G r ∧
      ∀ f, M.mem f E → ∀ y q, M.PairMember (kp_pair_l (ZF.modelsKP Z)) k y f →
        M.PairMember (kp_pair_l (ZF.modelsKP Z)) i q f →
        (Ssat_d (kp_pair_l (ZF.modelsKP Z)) A R E G m r f ↔
          M.PairMember (kp_pair_l (ZF.modelsKP Z)) k y q) := by
  let J := kp_pair_l (ZF.modelsKP Z)
  obtain ⟨j,jw,_,kj,ij⟩ := sbound_above_l J Z hw prog kw iw
  obtain ⟨s,js,sw⟩ := hw.1.2 j jw
  have diff {a} (aj : M.mem a j) : a ≠ j := fun e =>
    KP.mem_irrefl_d (ZF.modelsKP Z) j (e ▸ aj)
  obtain ⟨l,H,t,hH,cut,span,root,prev⟩ := number_test J Z hw wa tr pred space kw j jw n F prog
  have pre : Sbuild_d J ω n F l H t := ⟨hH,cut,span,root⟩
  obtain ⟨u,U,p,add,read⟩ := append_form J Z hw tr pred space hH edgeF
    (edgeArgs k j i) sw (push_mem ((js k).mpr (.inl kj))
      (push_mem js.predecessor_mem (fun _ => (js i).mpr (.inl ij))))
  obtain ⟨v,L,r,both,val⟩ := sfm_and_l J Z hw add.program (add.span t root) add.root
  obtain ⟨m,G,o,last,sat⟩ := sfm_ex_l J Z hw both.program jw both.root
  have out := ((pre.comp J add).comp J both).comp J last
  refine ⟨m,G,o,out,fun f fe y q ky iq => ?_⟩
  have fn := (space f).mp fe
  have ya := fn.output_mem_of_pairMember ky
  have qa := fn.output_mem_of_pairMember iq
  have check {z g} (za : M.mem z A) (upd : Senv_update_d J f j z g) :
      Ssat_d J A R E L v r g ↔ z = k ∧ M.PairMember J z y q := by
    have ge := (space g).mpr (upd.function_l J fn jw za)
    have jz := (upd.2 j z).mpr (.inl ⟨rfl,rfl⟩)
    have ky' := (upd.2 k y).mpr (.inr ⟨diff kj,ky⟩)
    have iq' := (upd.2 i q).mpr (.inr ⟨diff ij,iq⟩)
    have args : ∀ a, M.PairMember J (edgeArgs k j i a) (edgeArgs y z q a) g :=
      Fin.cases ky' (Fin.cases jz (fun _ => iq'))
    exact (val _ _ _ g ge).trans (and_congr
      ((add.sat_l J Z hH root _ _ _ g).symm.trans (prev g ge z jz))
      ((read g ge _ args).trans (edgeSat (ZF.modelsKP Z) tr za qa ya)))
  rw [sat _ _ _ f fe]
  constructor
  · rintro ⟨z,g,za,upd,h⟩
    obtain ⟨eq,edge⟩ := (check za upd).mp h
    exact eq ▸ edge
  · intro edge
    obtain ⟨g,upd,_⟩ := senv_update_exists_l J Z fn jw (wa k kw)
    exact ⟨k,g,wa k kw,upd,(check (wa k kw) upd).mpr ⟨rfl,edge⟩⟩

end UltimateL.CaptureModel
