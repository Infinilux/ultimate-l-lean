import ColumnZhuEvalPull
import ColumnZhuHchiWitness

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
variable {M : Structure.{0}}
set_option maxHeartbeats 3000000

section
variable (ψ : BinarySchema 1)
set_predicate ZhuSelectedRows / zhu_selected_rows_m (p:assign[1] a B F) in M using ψ satisfies zhu_selected_rows_read :=
  ⟪fn0_sat_l(a,B,F) ∧ ∀ t ∈ a, ∀ y ∈ B, rd_entry0_sat_l(t,y,F) → binary_pred_sat_l(p,t,y)⟫
end

noncomputable def zhuChoice (φ : BinarySchema 0) : BinarySchema 1 := {
  code := closedₛ[by
    change (rd_entry0_m (.bound 2 : Term 4) .newest (.bound 3)).FreeClosed ∧
      (binary_pred_m φ Fin.elim0 (.bound 1 : Term 5) .newest).FreeClosed ∧
      (binary_pred_m φ Fin.elim0 .newest (.bound 1 : Term 4)).FreeClosed
    exact ⟨rd_entry0_m_freeClosed _ _ _ rfl rfl rfl,
      binary_pred_closed_l φ Fin.elim0 _ _ (fun i=>Fin.elim0 i) rfl rfl,
      binary_pred_closed_l φ Fin.elim0 _ _ (fun i=>Fin.elim0 i) rfl rfl⟩]
    .existsE (.conj (rd_entry0_m (.bound 2) .newest (.bound 3))
      (.imp (.existsE (binary_pred_m φ Fin.elim0 (.bound 1) .newest))
        (binary_pred_m φ Fin.elim0 .newest (.bound 1)))) }

theorem zhu_choice_read (ext : Extensional M) (φ : BinarySchema 0) (f t y : M.Domain) :
    (zhuChoice φ).denote ⟨fun _=>f,fun _=>f⟩ t y ↔
      ∃ x,Rd_entry_d t x f∧
        ((∃ z,φ.denote ⟨Fin.elim0,fun _=>f⟩ x z)→φ.denote ⟨Fin.elim0,fun _=>f⟩ x y) := by
  simp only [zhuChoice,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    Formula.satisfies_imp_iff,rd_entry0_sat_l ext,binary_pred_sat_l]
  apply exists_congr
  intro x
  refine and_congr Iff.rfl (imp_congr ?_ ?_)
  · apply exists_congr
    intro z
    exact Formula.closed_env_l _ φ.code.closed (funext (Fin.cases rfl (Fin.cases rfl (fun i=>Fin.elim0 i))))
  · exact Formula.closed_env_l _ φ.code.closed (funext (Fin.cases rfl (Fin.cases rfl (fun i=>Fin.elim0 i))))

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- One actual selection graph for a fixed binary formula over the
hereditary structure, reflected into the SAME capture hull. In
particular a genuine existential witness at an evaluated input is the
value of an old captured representative at that same point. -/
theorem zhu_eval_witness
    {w χ H c R X d T a f A : M.Domain}
    (hw : M.IsOmega w) (reg : M.IsRegularCardinal I χ) (above : M.mem w χ)
    (hH : H_d I χ H) (model : Smem_d I c H R)
    (sub : Ssub_d I c d H R X T) (elem : Selem_d I w c d)
    (aX : M.mem a X) (fX : M.mem f X) (aDom : Fn0_d a A f)
    (AH : M.MemberSubset A H)
    (hn : Nonempty {x // M.mem x H})
    (φ : BinarySchema 0) :
    ∃ B F,M.mem B X∧M.mem F X∧Fn0_d a B F∧
      ∀ t x y : (rt_model_l H hn).Domain, M.mem t.val a →
        Rd_entry_d t.val x.val f → Rd_entry_d t.val y.val F →
          ((∃ z,φ.denote ⟨Fin.elim0,fun _=>(⟨f,sub.subset _ fX⟩ : (rt_model_l H hn).Domain)⟩ x z)→φ.denote ⟨Fin.elim0,fun _=>(⟨f,sub.subset _ fX⟩ : (rt_model_l H hn).Domain)⟩ x y) := by
  let N := rt_model_l H hn
  let tr := ZF.h_transitive_l I Z hH
  let fN : N.Domain := ⟨f,sub.subset _ fX⟩
  let aN : N.Domain := ⟨a,sub.subset _ aX⟩
  have extN := rt_model_ext_l Z.1 tr hn
  have entry (x y : N.Domain) (F : N.Domain) :
      Rd_entry_d x y F ↔ Rd_entry_d x.val y.val F.val := by
    let ρ : Env N 3 := ⟨fun i=>[x,y,F].get i,fun _=>x⟩
    exact ((rd_entry0_sat_l extN ρ (.bound (0:Fin 3)) (.bound 1) (.bound 2)).symm.trans
      ((rt_model_delta_l tr hn (rd_entry0_delta_l ..) ρ).trans
      (rd_entry0_sat_l Z.1 (image_env_l Subtype.val ρ) (.bound (0:Fin 3)) (.bound 1) (.bound 2))))
  let ψ := zhuChoice φ
  let σ : Env N 1 := ⟨fun _=>fN,fun _=>fN⟩
  have total : ∀ t,N.mem t aN → ∃ y,ψ.denote σ t y := by
    intro t ta
    obtain ⟨x,xa,tx⟩ := aDom.2.1 t.val ta
    let xN : N.Domain := ⟨x,AH x xa⟩
    classical
    by_cases ex : ∃ z,φ.denote ⟨Fin.elim0,fun _=>fN⟩ xN z
    · obtain ⟨y,xy⟩ := ex
      exact ⟨y,(zhu_choice_read extN φ fN t y).mpr ⟨xN,(entry t xN fN).mpr tx,fun _=>xy⟩⟩
    · exact ⟨fN,(zhu_choice_read extN φ fN t fN).mpr ⟨xN,(entry t xN fN).mpr tx,fun h=>(ex h).elim⟩⟩
  obtain ⟨B,F,BH,FH,fn,chosen⟩ := zhu_hchi_witness CM hw reg above hH hn ψ σ aN total
  let L := smdl_structure_l I (R:=R) model.1.2.1
  let U := smdl_structure_l I (R:=T) sub.target.2.1
  let ρ : Env L 2 := ⟨fun i=>[⟨a,sub.subset _ aX⟩,⟨f,sub.subset _ fX⟩].get i,fun _=>⟨f,sub.subset _ fX⟩⟩
  let η : Env U 2 := ⟨fun i=>[⟨a,aX⟩,⟨f,fX⟩].get i,fun _=>⟨f,fX⟩⟩
  let θ : BinarySchema 2 := {code := closedₛ zhu_selected_rows_m ψ (fun _=>.bound 3) (.bound 2) (.bound 1) .newest}
  let ρN : Env N 2 := ⟨fun i=>[aN,fN].get i,fun _=>fN⟩
  have read (B F : N.Domain) : θ.denote ρN B F ↔
      Fn0_d aN B F ∧ ∀ t,N.mem t aN→∀ y,N.mem y B→Rd_entry_d t y F→ψ.denote σ t y := by
    simp only [θ,schema_eval,zhu_selected_rows_read ψ extN,ZhuSelectedRows]
    simp [ρN,σ,Env.push,fin_cases,Definitional.Term.newest]
    intro _
    rfl
  let BN : N.Domain := ⟨B,BH⟩
  let FN : N.Domain := ⟨F,FH⟩
  have fnread (b g : N.Domain) : Fn0_d aN b g ↔ Fn0_d a b.val g.val := by
    let ρ₃ : Env N 3 := ⟨fun i=>[aN,b,g].get i,fun _=>aN⟩
    exact ((fn0_sat_l extN ρ₃ (.bound (0:Fin 3)) (.bound 1) (.bound 2)).symm.trans
      ((rt_model_delta_l tr hn (fn0_delta_l ..) ρ₃).trans
        (fn0_sat_l Z.1 (image_env_l Subtype.val ρ₃) (.bound (0:Fin 3)) (.bound 1) (.bound 2))))
  have selected : θ.denote ρN BN FN := (read BN FN).mpr ⟨
    (fnread BN FN).mpr (fn0_of_function_l (ZF.modelsKP Z) fn),
    fun t _ y _ ty=>chosen t y ((entry t y FN).mp ty)⟩
  have move (b g : N.Domain) : θ.denote ρ ⟨b.val,b.property⟩ ⟨g.val,g.property⟩ ↔
      θ.denote ρN b g := by
    exact (BinarySchema.denote_iff θ ρ _ _).trans
      ((smem_formula_l I model hn θ.code.erase ((ρN.push b).push g)).symm.trans
        (BinarySchema.denote_iff θ ρN b g).symm)
  obtain ⟨b₀,g₀,found⟩ := selem_binary_witness_l I Z hw sub elem θ ρ η
    (Fin.cases rfl (Fin.cases rfl (fun i=>Fin.elim0 i))) ⟨⟨B,BH⟩,⟨F,FH⟩,(move BN FN).mpr selected⟩
  let bN : N.Domain := ⟨b₀.val,sub.subset _ b₀.property⟩
  let gN : N.Domain := ⟨g₀.val,sub.subset _ g₀.property⟩
  obtain ⟨gg,rows⟩ := (read bN gN).mp ((move bN gN).mp found)
  have actual := (fnread bN gN).mp gg
  refine ⟨b₀.val,g₀.val,b₀.property,g₀.property,actual,?_⟩
  intro t x y ta tx ty
  have ty' := (entry t y gN).mpr ty
  have pick := rows t ta y (actual.bound_l ty).2 ty'
  obtain ⟨x',xe,imp⟩ := (zhu_choice_read extN φ fN t y).mp pick
  have xeq : x'.val=x.val := aDom.2.2 t.val ta x'.val (aDom.bound_l ((entry t x' fN).mp xe)).2
    x.val (aDom.bound_l tx).2 ((entry t x' fN).mp xe) tx
  exact (Subtype.ext xeq : x'=x) ▸ imp

#print axioms zhu_choice_read
#print axioms zhu_eval_witness
end UltimateL.RouteCol
