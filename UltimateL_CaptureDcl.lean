import UltimateL_CaptureSeparation

/-!
# Internal existence of the parameter-definable hull

In an ω-standard ambient ZF model the external definable closure of
a nonempty parameter set is a set of the model. Both the encoding and
the decoding of witnesses are proved. The ambient structure can be
ill-founded above ω. The high rank need not itself satisfy Separation.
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


variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    {c C : M.Domain}

set_predicate DclCode / dclFormula (ω c A C U x) in M using I :=
  ⟪∃ a i f, a ∈ C ∧ i ∈ ω ∧ Formula.satisfies_isFunctionFromTo_iff(f, ω, U) ∧
    (∃ g, senv_update_sat_l(f, i, x, g) ∧ satisfies_sat_l(ω, c, a, g)) ∧
    (∀ y ∈ A, (∃ g, senv_update_sat_l(f, i, y, g) ∧ satisfies_sat_l(ω, c, a, g)) →
      Formula.satisfies_extensionalEq_iff_eq(y, x))⟫

theorem numAcc (ext : Extensional M) {x : M.Domain} (num : Num_d n x) :
    Acc M.mem x := by
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    apply Acc.intro
    intro y hy
    obtain ⟨i,iy⟩ := (num_members_l ext num).mp hy
    exact ih i.val i.isLt iy

theorem std_of_numerals (ext : Extensional M) (std : Omega_std_d ω) : OmegaStandard M ω := by
  intro x hx
  obtain ⟨n,hi⟩ := std x hx
  exact numAcc ext hi

local notation "rd(" W ")" => (fun x y => Rd_entry_d x y W)

theorem dcl_code_encode (Z : M.Models ZF) (hw : M.IsOmega ω) (tr : M.TransitiveSet A)
    (pred : Spred_d I c A W R) (codes : Scode_d I ω C)
    (sub : Sub M U A) (ne : ∃ x, M.mem x U) (h : definableIn M rd(W) A U x) :
    M.mem x A ∧ DclCode I ω c A C U x := by
  obtain ⟨n,φ,a,ha,xa,sat,uniq⟩ := h
  obtain ⟨l,m,F,k,v,fm,hv,compile⟩ := source_compile_l I Z hw φ.compile φ.compile_closed
  obtain ⟨u,hu⟩ := ne
  obtain ⟨D,space⟩ := ZF.exists_functionSpace Z I ω U
  obtain ⟨E,he⟩ := ZF.exists_functionSpace Z I ω A
  have inj : Function.Injective v := by
    intro i j eq
    exact Fin.ext (num_injective_l (ZF.modelsKP Z) (hv i) (eq.symm ▸ hv j))
  have vw := fun i => num_mem_l Z.1 hw (hv i)
  obtain ⟨f,hf,bound⟩ := senv_params_l I Z space ⟨u,hu⟩ v (push u a) inj vw (push_mem hu ha)
  have fn := (space f).mp hf
  let L := smdl_structure_l I (R := R) pred.1.2.1
  let ρ : Env L n := ⟨fun i => ⟨a i,sub _ (ha i)⟩,fun _ => ⟨u,sub _ hu⟩⟩
  have read (y : M.Domain) (ya : M.mem y A) (g : M.Domain) (upd : Senv_update_d I f (v 0) y g) :
      Satisfies_d I ω c l g ↔ Sat M rd(W) A φ (push y a) := by
    let y' : L.Domain := ⟨y,ya⟩
    have map : ∀ i, M.PairMember I (v i) ((ρ.push y').bound i).val g := by
      intro i
      refine Fin.cases ((upd.2 _ _).mpr (Or.inl ⟨rfl,rfl⟩)) (fun j => ?_) i
      have neq : v j.succ ≠ v 0 := by
        intro eq
        exact Fin.succ_ne_zero _ (inj eq)
      rw [show ((ρ.push y').bound j.succ).val = a j by
        simp only [Env.push, fin_cases_succ]; rfl]
      have b := bound j.succ
      rw [push_succ] at b
      exact (upd.2 _ _).mpr (Or.inr ⟨neq,b⟩)
    have gf := upd.function_l I (fn.mono_target_l I sub) (vw 0) ya
    refine (satisfies_decode_l I Z.1 pred.1 fm he).trans
      ((compile A R pred.1.2.1 E he g ((he g).mpr gf) (ρ.push y') map).trans ?_)
    have hs := Form.compile_sat I pred (ZF.modelsKP Z) tr φ (ρ.push y')
    rw [push_values I pred ρ y'] at hs
    exact hs
  obtain ⟨g,upd,_⟩ := senv_update_exists_l I Z (fn.mono_target_l I sub) (vw 0) xa
  refine ⟨xa,l,v 0,f,(codes l).mpr ⟨m,F,k,fm⟩,vw 0,fn,⟨g,upd,(read x xa g upd).mpr sat⟩,?_⟩
  rintro y ya ⟨p,hp,h⟩
  exact uniq y ya ((read _ ya p hp).mp h)

theorem dcl_code_decode (Z : M.Models ZF) (hw : M.IsOmega ω) (std : OmegaStandard M ω)
    (tr : M.TransitiveSet A) (code : RelationCoding M A W r)
    (pred : Spred_d I c A W R) (codes : Scode_d I ω C)
    (sub : Sub M U A) (ne : ∃ x, M.mem x U)
    (h : M.mem x A ∧ DclCode I ω c A C U x) : definableIn M r A U x := by
  obtain ⟨xa,a,i,f,ha,hi,hf,⟨g,upd,sat⟩,uniq⟩ := h
  obtain ⟨n,F,l,prog⟩ := (codes a).mp ha
  obtain ⟨E,space⟩ := ZF.exists_functionSpace Z I ω A
  obtain ⟨H,table⟩ := seval_exists_l I Z A R E F prog.2.1.2.1.1
  have acc := std l (hw.transitive (ZF.modelsKP Z) n prog.2.1.1 l prog.2.2)
  obtain ⟨vars,hv,reified⟩ := reify_step I Z tr code pred prog.2.1 space table acc prog.2.2
  obtain ⟨m,slots,v,vu,agrees⟩ := name_slots I hf ne vars hv
  obtain ⟨φ,truth⟩ := reified (m+1) (rebind (M := M) i slots)
  have fn := hf.mono_target_l I sub
  have read (y q : M.Domain) (hy : M.mem y A) (qu : Senv_update_d I f i y q) :
      Satisfies_d I ω c a q ↔ Sat M r A φ (push y v) :=
    (satisfies_decode_l I Z.1 pred.1 prog space).trans
      (truth q ((space q).mpr (qu.function_l I fn hi hy)) _ (rebind_agree I qu agrees))
  refine ⟨m,φ,v,vu,xa,(read _ _ xa upd).mp sat,?_⟩
  intro y ya sy
  obtain ⟨q,qu,_⟩ := senv_update_exists_l I Z fn hi ya
  exact uniq y ya ⟨q,qu,(read _ _ ya qu).mpr sy⟩

include I in
theorem dcl_exists (Z : M.Models ZF) (hw : M.IsOmega ω) (std : Omega_std_d ω)
    (tr : M.TransitiveSet A) (wa : Sub M W A)
    (rel : M.IsSetRelationOn (kp_pair_l (ZF.modelsKP Z)) W A)
    (sub : Sub M U A) (ne : ∃ x, M.mem x U) : ∃ H, Dcl M rd(W) A U H := by
  have ne' : ∃ x, M.mem x A := by
    obtain ⟨x,hx⟩ := ne
    exact ⟨x,sub _ hx⟩
  obtain ⟨c,R,pred⟩ := spred_exists_l I Z ne' wa
  obtain ⟨C,codes⟩ := scode_exists_l I Z hw
  obtainₛ H,defn := ⟪x ∈ A | DclCode(ω,c,A,C,U,x)⟫ using I
  refine ⟨H,fun x => (defn x).trans ⟨?_,dcl_code_encode I Z hw tr pred codes sub ne⟩⟩
  exact dcl_code_decode I Z hw (std_of_numerals Z.1 std) tr
    (coding_of_relation (ZF.modelsKP Z) rel) pred codes sub ne

variable (zfC : M.Models ZFC) {θ : M.Domain} {kind : Kind} {names : List M.Domain}
local notation "I₀" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zfC))

/-- The smallness proof does not rely on definable Skolem choices:
the minimal definable hull is a subset of an arbitrary small Skolem hull. -/
theorem dcl_hull (hw : M.IsOmega ω) (std : Omega_std_d ω)
    (above : M.mem ω κ) (card : M.IsCardinal I₀ κ)
    (rank : V_d I₀ θ A) (lim : M.IsLimitOrdinal θ)
    (rel : M.IsSetRelationOn I₀ W A) (wo : M.IsSetCodedWellOrder I₀ W A)
    (hx : XCond I₀ kind ω κ rd(W) A names X)
    (sy : Small I₀ kind ω κ Y) (ya : Sub M Y A) :
    ∃ U H, M.IsUnionOfTwo U X Y ∧ Dcl M rd(W) A U H ∧ Sub M X H ∧ Sub M Y H ∧
      XCond I₀ kind ω κ rd(W) A names H := by
  let Z := ZFC.models_zf_l zfC
  have tr := v_transitive_l I₀ rank
  have wa := relation_subset Z lim rank rel
  obtain ⟨α,ha⟩ := lim.2.1
  have aa := ZF.v_ordinal_mem_l I₀ Z rank ha
  obtain ⟨u,ux,_⟩ := (tarskiVaught M rd(W) A X hx.1.1).mp hx.1
    (.eq 0 0 : Form 1) (fun _ => α) (fun j => j.elim0) ⟨α,aa,by rw [Sat]⟩
  obtain ⟨U,un⟩ := KP.exists_unionOfTwo (ZF.modelsKP Z) X Y
  have ua : Sub M U A := fun x h => ((un x).mp h).elim (hx.1.1 x) (ya x)
  obtain ⟨H,d⟩ := dcl_exists I₀ Z hw std tr wa rel ua ⟨u,(un u).mpr (Or.inl ux)⟩
  have xh : Sub M X H := fun v hv => d.base ua _ ((un _).mpr (Or.inl hv))
  have yh : Sub M Y H := fun v hv => d.base ua _ ((un _).mpr (Or.inr hv))
  obtain ⟨_,_,_,_,sk,_⟩ := skolem_exists I₀ zfC hw tr ⟨α,aa⟩ wa
  obtain ⟨P,seed,cond⟩ := sk.seed zfC hw above card hx sy ya
  have up : Sub M U P := fun v hv => ((un v).mp hv).elim (seed.1 v) (seed.2.1 v)
  exact ⟨U,H,un,d,xh,yh,d.elementary Z wo,fun v h => xh v (hx.2.1 v h),
    cond.2.2.mono Z (d.minimal cond.1 up)⟩

end UltimateL.CaptureModel
