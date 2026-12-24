import UltimateL_WoodinSteelNamedSharpSeed
import YesMetaZFC.Model.SetTheory.EM.RealizationCollapse
/-! Marked term-hull construction. The private compiler compile_unique_app is
adapted from the private st_schema_app_l in YesMetaZFC/Model/SetTheory/EM/RelativeWitness.lean
(pinned fdf328e5e071); copyright 2026 lanxinge and the YesMetaZFC contributors.
Apache-2.0: see third_party/YesMetaZFC/LICENSE and NOTICE. Changed namespace
and name; the source helper is reused to retain its finite-syntax meaning. -/
namespace UltimateL.Intro.RankMarker.SteelCaseTwo
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive
universe v
variable {M : Structure.{0}}
private theoremₛ compile_unique_app (z : M.Models ZF) {ω c X R u C S T D K : M.Domain}
    (hw : M.IsOmega ω) (source : Smem_d (kp_pair_l (ZF.modelsKP z)) c X R)
    (weak : Wsk_d (kp_pair_l (ZF.modelsKP z)) ω c X u C S T D K)
    {nx : Nonempty {x // M.mem x X}} {G : Type v} (seed : G → M.Domain) {n : Nat} (ψ : UnarySchema n)
    (t : Fin n → Wt_term_m G (St_label_m (kp_pair_l (ZF.modelsKP z)) ω T))
    (ρ : Env (rt_model_l X nx) n) (x : (rt_model_l X nx).Domain)
    (values : ∀ i, Wt_eval_d (kp_pair_l (ZF.modelsKP z)) K seed
      (St_realize_m (kp_pair_l (ZF.modelsKP z)) (t i)) (ρ.bound i).val)
    (unique : ∀ y, ψ.denote ρ y ↔ y = x) :
    ∃ l : St_label_m (kp_pair_l (ZF.modelsKP z)) ω T,
      Wt_eval_d (kp_pair_l (ZF.modelsKP z)) K seed
        (St_realize_m (kp_pair_l (ZF.modelsKP z)) (.app l n t)) x.val := by
  let kp := ZF.modelsKP z
  let I := kp_pair_l kp
  let N := smdl_structure_l I (R := R) source.1.2.1
  let φ₀ : Formula 1 (n+1) := pred_m ψ (fun i => .bound i.castSucc) (.bound (Fin.last n))
  let φ : Formula 0 (n+1) := source_core_l φ₀
  have fc := source_core_closed_l φ₀ (pred_m_freeClosed ψ _ _ (fun _ => rfl) rfl)
  obtain_dep ⟨l,arity,same⟩ := st_label_exists_l I z hw weak φ fc
  cases l with
  | mk d η ηc l raw =>
    change d = n at arity
    subst d
    change HEq η φ at same
    cases same
    obtain_dep ⟨a,i,li,code⟩ := raw
    obtain_dep ⟨s,seq⟩ := wt_seq_exists_l I kp (fun j => (ρ.bound j).val)
    have ev (y : N.Domain) : St_pred_d (N := N) φ ρ.free ρ.bound y ↔ ψ.denote ρ y := by
      let τ : Env (rt_model_l X nx) (n+1) := ⟨Fin.lastCases y ρ.bound,ρ.free⟩
      let η : Env N (n+1) := ⟨τ.bound,τ.free⟩
      have bound : (fun i : Fin n => (.bound i.castSucc : Term (n+1)).eval τ) = ρ.bound := by
        funext i
        exact Fin.lastCases_castSucc (motive := fun _ => (rt_model_l X nx).Domain) (last := y) (cast := ρ.bound) i
      have last : (.bound (Fin.last n) : Term (n+1)).eval τ = y :=
        Fin.lastCases_last (motive := fun _ => (rt_model_l X nx).Domain) (last := y) (cast := ρ.bound)
      have params : (⟨fun i : Fin n => (.bound i.castSucc : Term (n+1)).eval τ,τ.free⟩ :
          Env (rt_model_l X nx) n) = ρ := by
        rcases ρ with ⟨p,f⟩
        exact congrArg (fun p => (⟨p,f⟩ : Env (rt_model_l X nx) n)) bound
      exact (source_core_sat_l φ₀ η).trans
        ((smem_formula_l I source nx φ₀ τ).symm.trans (by
          rw [pred_sat_l,params,last]))
    let u₀ : N.Domain := ⟨u,weak.point⟩
    have read : St_unique_d (N := N) φ ρ.free ρ.bound x :=
      ⟨(ev x).mpr ((unique x).mpr rfl),fun y hy => (unique y).mp ((ev y).mp hy)⟩
    have pad := st_pad_self_l u₀ (ρ.bound : Fin n → N.Domain)
    have vx := (code.unique_l I z hw source.1 u₀ x ρ.bound ρ.free seq).mpr (pad.symm ▸ read)
    obtain_dep ⟨p,lp⟩ := I.total l.val s
    obtain_dep ⟨k,hk⟩ := num_exists_l kp n
    have hs := (weak.params s).mpr ⟨k,num_mem_l z.1 hw hk,seq.function_l I kp hk (fun j => (ρ.bound j).property)⟩
    have hp := (weak.domain p).mpr ⟨l.val,l.property,s,hs,lp⟩
    exact_pack ⟨⟨n,φ,ηc,l,a,i,li,code⟩,fun j => (ρ.bound j).val,s,p,values,seq,lp,
      (weak.spec p x.val).mpr ⟨hp,a,i,l.val,s,li,lp,Or.inl vx⟩⟩


variable (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_option maxHeartbeats 2400000 in
/- The literal C and all real numbers are term generators. The default used
in the EM operators is B itself, not a code for C. -/
theorem named_supported_terms_witness
    {w κ c X L B R C S V Cw Sw T Dw G : M.Domain}
    (hw : M.IsOmega w) (src : Smem_d I c X L) (weak : Wsk_d I w c X B Cw Sw T Dw G)
    {nx : Nonempty {v // M.mem v X}} (native : (rt_model_l X nx).Models ZF)
    (wx : M.mem w X) (rx : M.mem R X) (cx : M.mem C X) (sx : M.mem S X)
    (sp : Baire_d (kp_pair_l (ZF.modelsKP native)) (⟨w,wx⟩ : (rt_model_l X nx).Domain) ⟨R,rx⟩)
    (std : Omega_std_d (M:=rt_model_l X nx) (⟨w,wx⟩ : (rt_model_l X nx).Domain))
    (cr : (rt_model_l X nx).MemberSubset ⟨C,cx⟩ ⟨R,rx⟩)
    (base : Seed (M:=rt_model_l X nx) ⟨C,cx⟩ ⟨R,rx⟩ ⟨S,sx⟩)
    (all : ∀ x : (rt_model_l X nx).Domain, La_d (⟨S,sx⟩ : (rt_model_l X nx).Domain) x)
    (cb : M.mem C B) (rb : M.MemberSubset R B)
    {n} (φ : UnarySchema n) (ρ : Env (rt_model_l X nx) n)
    (t : Fin n → Bq_term_m I w B κ T V)
    (values : ∀ i, Wt_eval_d I G bp_seed_l (St_realize_m I (t i).val) (ρ.bound i).val)
    (yes : ∃ x, φ.denote ρ x) :
    ∃ x, φ.denote ρ x ∧ ∃ s : Bq_term_m I w B κ T V, Wt_eval_d I G bp_seed_l (St_realize_m I s.val) x.val := by
  let N := rt_model_l X nx
  let P (x : N.Domain) := ∃ s : Bq_term_m I w B κ T V, Wt_eval_d I G bp_seed_l (St_realize_m I s.val) x.val
  have dcl : UniqueClosed P := by
    intro m ψ η x args one
    obtain ⟨f,ev⟩ := wt_collect_l args
    obtain ⟨l,lg⟩ := compile_unique_app Z hw src weak bp_seed_l ψ (fun i => (f i).val) η x ev one
    refine ⟨⟨.app l m (fun i => (f i).val),?_⟩,lg⟩
    intro a ha
    simp only [Wt_term_m.ord_support,List.mem_flatten,List.mem_ofFn] at ha
    obtain ⟨_,⟨i,rfl⟩,hi⟩ := ha
    exact (f i).property a hi
  have gen (x : N.Domain) (xb : M.mem x.val B) : P x :=
    ⟨⟨.gen (.inl ⟨x.val,xb⟩),by simp [Bp_supported_d,Wt_term_m.ord_support]⟩,rfl⟩
  exact named_generators_tarski_vaught native sp std cr base dcl (gen _ cb) (fun r h => gen r (rb r.val h))
    all φ ρ (fun i => ⟨t i,values i⟩) yes

#print axioms named_supported_terms_witness
end UltimateL.Intro.RankMarker.SteelCaseTwo
