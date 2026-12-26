import UltimateL_WoodinWeakCollapseTrees
import UltimateL_SharedCuts
import YesMetaZFC.SetTheory.Stationary.CountableSharpTreeCover

/-! # Rooted signed cover for an arbitrary fixed query

Use the existing joint, name and rooted-tree constructors. Unlike the
sharp-root application, no particular formula or ordinal interpretation is
built into the cover argument. Truth transfer from collapsed correct hulls
is separate from the construction of a branch in one of the two trees.
-/

namespace UltimateL.Intro.WeakCollapse

open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing

universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- Turn a signed accepted condition from the collapsed hull into the
corresponding query answer on the same background real. The input
`correct` is only local truth agreement for the supplied hull and real;
it makes no assertion about trees or any generic extension of the ambient. -/
theorem query_of_correct_hull_root {N : Structure.{u}} (ZN : N.Models ZF)
    {P U w a σ τ b p : N.Domain} {G : N.Domain → Prop}
    (O : Cond_order_d N P U P) (gen : Generic_d N P U P G)
    {j : N.Domain → M.Domain} {Γ E q x : M.Domain}
    (real : Fn_value_d ZN j P U P w τ G x)
    (name : Name_d N P σ) (hb : G b) (hp : G p)
    (φ : Formula 1 4) (closed : φ.FreeClosed)
    (correct : ∀ (k : N.Domain → (extension_l N ZN P U P G).Domain) (v y),
      Qval_d N P U P G σ v → Qval_d N P U P G τ y →
      (∀ t, Gval_d N P U P G t (k t)) →
      Fn_read_d j k y x →
      (Formula.satisfies (⟨fun i => [v,k w,k a,y].get i,fun _ => v⟩ :
        Env (extension_l N ZN P U P G) 4) φ ↔ Query Z Γ E q x))
    (sign : Bool) (force : Qs_force_d (if sign then φ else .neg φ) P U σ w a τ b p) :
    if sign then Query Z Γ E q x else ¬ Query Z Γ E q x := by
  obtain ⟨k,y,yq,ground,_,read⟩ := real
  obtain ⟨v,vq⟩ := name_value_l (R := U) (z := P) (U := G) name
  have same := correct k v y vq yq ground read
  cases sign
  · have force' : Qs_force_d (.neg φ) P U σ w a τ b p := force
    have h := (qs_truth_l ZN O gen (φ := .neg φ) (by exact closed)
      (ω := w) (a := a) hb k ground vq yq).mp ⟨p,hp,force'⟩
    exact not_congr same |>.mp ((Formula.satisfies_neg_iff _ _).mp h)
  · have force' : Qs_force_d φ P U σ w a τ b p := force
    exact same.mp ((qs_truth_l ZN O gen closed (ω := w) (a := a) hb k ground vq yq).mp
      ⟨p,hp,force'⟩)

/-- For a fixed closed forcing-root formula, the checked images of the
two actual rooted trees cover every real in this forcing extension.
The trees share the same registered parameters and the same name
and hull columns. This is the extension half of tree production;
ground soundness is an independent application of correct hulls. -/
theorem signed_extension_cover
    {κ H₀ c X R u S L T E K Ws D J Ys ds hs Fs As Zg Yg dg hg lg rg Fg Ag C₀ Z₀ W Y a b c' d' l r F A de df Zn Wn Hn an bn cn dn ln rn Yn dx dh Fn An positive negative}
    (source : Smem_d I c X R) (trans : M.TransitiveSet X)
    (ω P V σ a₀ : (smdl_structure_l I (R := R) source.1.2.1).Domain)
    (hw : M.IsOmega ω.val) (cert : Zc_model_d I ω.val c X R)
    (reg : M.IsRegularCardinal I κ) (above : M.mem ω.val κ) (hered : H_d I κ H₀)
    (contains : M.MemberSubset H₀ X) (pH : M.mem P.val H₀)
    (O : Cond_order_d (smdl_structure_l I (R := R) source.1.2.1) P V P)
    (name : Name_d (smdl_structure_l I (R := R) source.1.2.1) P σ)
    (sh : Sh_tree_d Z ω.val c X R u S L T E K Ws D J Ys ds hs Fs As)
    (gn : Gn_tree_d Z ω.val X P.val V.val Zg Yg dg hg lg rg Fg Ag)
    (joint : Jt_tree_d Z ω.val X P.val C₀ Ys Yg Zg Fs As Fg Ag ds dg hg lg Z₀ W Y a b c' d' l r F A)
    (link : Nr_link_d Z joint V.val de df Zn Wn Hn an bn cn dn ln rn Yn dx dh Fn An)
    (params : Jt_params_d ω.val X P.val V.val C₀)
    {φ : Formula 1 4} (closed : φ.FreeClosed)
    (pos : Qs_tree_d Z φ link.tree σ.val a₀.val positive)
    (neg : Qs_tree_d Z (.neg φ) link.tree σ.val a₀.val negative)
    {G} (gen : Generic_d M P.val V.val P.val G) :
    let U := extension_l M Z P.val V.val P.val G
    let native := ZFC.models_zf_l (cert.native_l I Z hw)
    let O' := image_cond_order_l (ZF.modelsKP native) Z.1 Subtype.val (fun _ _ eq => Subtype.ext eq)
      (smem_full_l I source trans) O
    let ZU := preserves_zf_l O' Z gen
    ∃ j : FullMap M U, (∀ a, Gval_d M P.val V.val P.val G a (j.map a)) ∧
      Cr_tree_total_d ZU (fun i => [j.map ω.val,j.map Yn,j.map Fn,j.map positive,j.map negative].get i) := by
  let N := smdl_structure_l I (R := R) source.1.2.1
  let native := ZFC.models_zf_l (cert.native_l I Z hw)
  have full := smem_full_l I source trans
  let O' := image_cond_order_l (ZF.modelsKP native) Z.1 Subtype.val (fun _ _ eq => Subtype.ext eq) full O
  let ZU := preserves_zf_l O' Z gen
  let G₀ : N.Domain → Prop := G ∘ Subtype.val
  let Nh := extension_l N native P V P G₀
  obtain ⟨j,ground⟩ := check_map Z O' gen
  obtain ⟨g,names⟩ := Smem_d.hereditary_real_names_l C hw reg above hered source trans contains native pH
    ω.property O gen j.map ground
  obtain ⟨b,hb⟩ := g.inhabited
  refine ⟨j,ground,?_⟩
  change ∀ x, Fn0_d (j.map ω.val) (j.map ω.val) x →
    Tp_projection_d (kp_pair_l (ZF.modelsKP ZU)) (j.map ω.val) (j.map ω.val) (j.map Yn) (j.map Fn) (j.map positive) x ∨
    Tp_projection_d (kp_pair_l (ZF.modelsKP ZU)) (j.map ω.val) (j.map ω.val) (j.map Yn) (j.map Fn) (j.map negative) x
  intro x real
  obtain ⟨τ,named⟩ := names x real
  obtain ⟨k,y,value,check,typed,graph⟩ := named
  obtain ⟨z,zv⟩ := name_value_l (R := V) (z := P) (U := G₀) name
  let ρ : Env Nh 4 := ⟨fun i => [z,k ω,k a₀,y].get i,fun _ => z⟩
  have project {ψ : Formula 1 4} (hψ : ψ.FreeClosed) {B : M.Domain}
      (tree : Qs_tree_d Z ψ link.tree σ.val a₀.val B) (sat : Formula.satisfies ρ ψ) :
      Tp_projection_d (kp_pair_l (ZF.modelsKP ZU)) (j.map ω.val) (j.map ω.val) (j.map Yn) (j.map Fn) (j.map B) x := by
    obtain ⟨p,hp,force⟩ := (qs_truth_l native O g hψ (ω := ω) (a := a₀)
      hb k check zv value).mpr sat
    obtain ⟨q,fq,br,read⟩ := tree.extension_complete_l C hψ source trans ω P V σ a₀ p b τ
      hw cert O gen j.map j.inj j.full ground sh gn joint link params hp hb real
      ⟨k,y,value,check,typed,graph⟩ name force
    exact ⟨q,fn0_function_l (ZF.modelsKP ZU) fq,br,fn0_function_l (ZF.modelsKP ZU) real,read⟩
  by_cases yes : Formula.satisfies ρ φ
  · exact .inl (project closed pos yes)
  · exact .inr (project (by exact closed) neg ((Formula.satisfies_neg_iff _ _).mpr yes))


/-- A projected branch decodes a *single* actual countable hull whose
collapse carries an accepted signed forcing assertion about the projected
real. A registered closure operation is recovered from the branch, so
the correctness assumption applies only to hulls closed under that
operation. No branch soundness assumption occurs in the inputs. -/
theorem projection_of_correct_hulls {φ : Formula 1 4} (hc : φ.FreeClosed) {sign : Bool}
    {c X R u S L T E K Ws D J Ys ds hs Fs As Zg Yg dg hg lg rg Fg Ag C₀ Z₀ W Y a b c' d' l r F A de df Zn Wn Hn an bn cn dn ln rn Yn dx dh Fn An Bq x f tag Γ E₀ q}
    (source : Smem_d I c X R) (trans : M.TransitiveSet X)
    (ω P V σ a₀ : (smdl_structure_l I (R := R) source.1.2.1).Domain)
    (hw : M.IsOmega ω.val) (cert : Zc_model_d I ω.val c X R)
    (O : Cond_order_d (smdl_structure_l I (R := R) source.1.2.1) P V P)
    (sh : Sh_tree_d Z ω.val c X R u S L T E K Ws D J Ys ds hs Fs As)
    (gn : Gn_tree_d Z ω.val X P.val V.val Zg Yg dg hg lg rg Fg Ag)
    (joint : Jt_tree_d Z ω.val X P.val C₀ Ys Yg Zg Fs As Fg Ag ds dg hg lg Z₀ W Y a b c' d' l r F A)
    (link : Nr_link_d Z joint V.val de df Zn Wn Hn an bn cn dn ln rn Yn dx dh Fn An)
    (tree : Qs_tree_d Z (if sign then φ else .neg φ) link.tree σ.val a₀.val Bq)
    (params : Jt_params_d ω.val X P.val V.val C₀)
    (σC : ∃ i, Rd_entry_d i σ.val C₀) (aC : ∃ i, Rd_entry_d i a₀.val C₀)
    (tagT : M.mem tag T)
    (operation : ∀ v p y, I.Codes p tag v → (Rd_entry_d p y K ↔ Rd_entry_d v y f))
    (correct : ∀ N cN RN H B π j cB RB P' V' G,
      Gh_model_d Z ω.val c X R N cN RN P.val V.val H →
      M.CardinalLessOrEqual I N ω.val → Fs_closed_d I ω.val f N →
      ∀ collapse : Gh_collapse_d Z ω.val c X N cN P.val V.val H B π j cB RB P' V' G,
        let U := smdl_structure_l I (R := RB) collapse.model.1.2.1
        let ZU := ZFC.models_zf_l (collapse.theory.native_l I Z hw)
        let p : U.Domain := ⟨P',(collapse.collapse.function.bound_l collapse.conditions).2⟩
        let t : U.Domain := ⟨V',(collapse.collapse.function.bound_l collapse.order).2⟩
        ∀ hwB : M.mem ω.val B, ∀ σ' a' τ' b' p' : U.Domain,
          Rd_entry_d σ.val σ'.val π → Rd_entry_d a₀.val a'.val π →
          M.mem b'.val G → M.mem p'.val G →
          Qs_force_d (if sign then φ else .neg φ) p t σ' ⟨ω.val,hwB⟩ a' τ' b' p' →
          Fn_value_d ZU Subtype.val p t p ⟨ω.val,hwB⟩ τ' (fun z => M.mem z.val G) x →
          if sign then Query Z Γ E₀ q x else ¬ Query Z Γ E₀ q x)
    (projected : Tp_projection_d I ω.val ω.val Yn Fn Bq x) :
    if sign then Query Z Γ E₀ q x else ¬ Query Z Γ E₀ q x := by
  have closed : (if sign then φ else (Definitional.Formula.neg φ)).FreeClosed := by
    cases sign <;> exact hc
  obtain ⟨v,fv,branch,proj⟩ := projected
  obtain ⟨x',h',t',z',v',u',m',n',N,cN,RN,H,B,π,j,cB,RB,P',V',G,
    _,cols,_,_,hull,count,closedN,collapse,_,hwB,σ',a',τ',b',p',σπ,aπ,hb,hp,force,named⟩ :=
    tree.sound_l Z closed source trans ω P V σ a₀ hw cert O sh gn joint link params σC aC fv branch
  have col : Fseq_recode_d I dx v x := by
    refine ⟨proj.1.1.1,fun i y => ?_⟩
    constructor
    · intro e
      obtain ⟨z,t,iz,pair⟩ := (proj.2 i y).mp e
      exact ⟨z,iz,(link.tree.letters.read z y t (fv.output_mem_of_pairMember iz) pair).1⟩
    · rintro ⟨z,iz,zy⟩
      have hz := fv.output_mem_of_pairMember iz
      obtain ⟨a,_,t,_,pair⟩ := (link.tree.letters.product z).mp hz
      have eq := link.tree.letters.query.1.2 z y a zy (link.tree.letters.read z a t hz pair).1
      subst a
      exact (proj.2 i y).mpr ⟨z,t,iz,pair⟩
  have eq := cols.query.unique_l I Z.1 col
  subst x'
  have closedF : Fs_closed_d I ω.val f N := by
    intro n v y hn fv vy
    obtain ⟨p,pair⟩ := I.total tag v
    exact closedN y ⟨n,v,tag,p,hn,fv,tagT,pair,(operation v p y pair).mpr vy⟩
  exact correct N cN RN H B π j cB RB P' V' G hull count closedF collapse hwB σ' a' τ' b' p'
    σπ aπ hb hp force named


/-- Finish one canonical-collapse probe from the two independently
proved half-statements: soundness in the ground from correct hulls and
totality in the indicated canonical generic extension from the rooted
tree construction. Ordinary forcing truth supplies the actual forced
sentence, rather than a pointwise external substitute. -/
theorem canonical_probe_of_signed_hulls
    {w R Γ E q A B U H Y F T₀ T₁ : M.Domain}
    (count : ∃ l : Nat → M.Domain, Function.Surjective l)
    (baire : Baire_d I w R) (out : Output Z R Γ E q A)
    (ord : Cond_order_d M B U B) (ne : ∃ p, M.mem p B)
    (pair : M.IsCartesianProduct I Y w H) (space : Fseq_space_d I w Y F)
    (pos : Tree_d F T₀) (neg : Tree_d F T₁)
    (sound₀ : ∀ x, Tp_projection_d I w w Y F T₀ x → Query Z Γ E q x)
    (sound₁ : ∀ x, Tp_projection_d I w w Y F T₁ x → ¬ Query Z Γ E q x)
    (cover : ∀ {G} (g : Generic_d M B U B G),
      let W := extension_l M Z B U B G
      let ZW := preserves_zf_l ord Z g
      ∃ j : FullMap M W, (∀ a, Gval_d M B U B G a (j.map a)) ∧
        Cr_tree_total_d ZW (fun i => [j.map w,j.map Y,j.map F,j.map T₀,j.map T₁].get i)) :
    (∀ x, Fn0_d w w x → (Tp_projection_d I w w Y F T₀ x ↔ M.mem x A) ∧
      (Tp_projection_d I w w Y F T₁ x ↔ ¬ M.mem x A)) ∧
      Cr_force_cover_d (M := M) B U w Y F T₀ T₁ := by
  have forced : Cr_force_cover_d (M := M) B U w Y F T₀ T₁ := by
    intro b hb _
    let fields : Fin 5 → M.Domain := fun i => [w,Y,F,T₀,T₁].get i
    obtain ⟨τ,check⟩ := Classical.axiomOfChoice (fun i =>
      (zf_check_l M Z hb (fields i)).imp fun _ h => h.1)
    have names i : Name_d M B (τ i) := check_name_l M (check_range_l M Z) hb (check i)
    refine ⟨τ,check,forces_countable C ord count cr_tree_total_m cr_tree_total_m_freeClosed τ names hb ?_⟩
    intro G g gb ρ value
    obtain ⟨j,ground,tot⟩ := cover g
    have eq i : ρ.bound i = j.map (fields i) :=
      (show Gval_d M B U B G (fields i) (ρ.bound i) from ⟨b,τ i,gb,check i,value i⟩).unique_l
        ord Z g (ground _)
    have same : ρ.bound = fun i => [j.map w,j.map Y,j.map F,j.map T₀,j.map T₁].get i :=
      funext (Fin.cases (eq 0) (Fin.cases (eq 1) (Fin.cases (eq 2)
        (Fin.cases (eq 3) (Fin.cases (eq 4) (fun i => i.elim0))))))
    exact (cr_tree_total_sat_l (preserves_zf_l ord Z g) ρ).mpr (same.symm ▸ tot)
  refine ⟨fun x fx => ?_,forced⟩
  have old := FMW.old_cover Z C count ord ne baire.1 pair space pos neg forced fx
  have fwd (p : Tp_projection_d I w w Y F T₀ x) : M.mem x A :=
    (out x).mpr ⟨(baire.2 x).mpr (fn0_function_l (ZF.modelsKP Z) fx),sound₀ x p⟩
  have rev (p : Tp_projection_d I w w Y F T₁ x) : ¬ M.mem x A :=
    fun h => sound₁ x p ((out x).mp h).2
  exact ⟨⟨fwd,fun h => old.resolve_right (fun p => rev p h)⟩,
    ⟨rev,fun h => old.resolve_left (fun p => h (fwd p))⟩⟩

#print axioms canonical_probe_of_signed_hulls
#print axioms projection_of_correct_hulls
#print axioms query_of_correct_hull_root
#print axioms signed_extension_cover

end UltimateL.Intro.WeakCollapse
