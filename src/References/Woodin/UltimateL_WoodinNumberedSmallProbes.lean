import UltimateL_WoodinNumberedRankComplement
import UltimateL_SteelRQComplement
import UltimateL_SteelRecodedComplement
import YesMetaZFC.Model.Forcing.Proper.Hereditary.Cardinal

/-! # One actual numbered pair for every small probe
The rank bound is a regular cardinal of the birth model. Any internally
smaller forcing preserves that cardinal, so the actual checked pair
constructed once in the birth model covers newly added reals. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Pmax Relative Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Sealing.Measure
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- Non-smallness of the probe is not assumed; its strict internal size
gives the ordinal injection used by the generic regularity theorem. -/
theorem checked_regular_of_small_probe {w κ P U : M.Domain} {G : M.Domain → Prop}
    (hw : M.IsOmega w) (wk : M.mem w κ) (reg : M.IsRegularCardinal I κ)
    (O : Cond_order_d M P U P) (small : M.CardinalLess I P κ) (gen : Generic_d M P U P G)
    (j : FullMap M (extension_l M Z P U P G))
    (ground : ∀ a, Gval_d M P U P G a (j.map a)) :
    (extension_l M Z P U P G).IsRegularCardinal (kp_pair_l (ZF.modelsKP (preserves_zf_l O Z gen))) (j.map κ) := by
  obtain ⟨μ,lt,bound⟩ := ZF.ordinal_small_bound_l I Z reg.isCardinal.1 small
  obtain ⟨b,hb⟩ := gen.inhabited
  obtain ⟨e,check,full,inj⟩ := check_map_l O Z gen hb
  have eq : e = j.map := funext fun a =>
    (gval_check_map_l O Z gen hb e check a (j.map a)).mp (ground a)
  subst e
  exact small_regular_l O CM gen hw wk lt bound hb j.map j.inj j.full check reg

/-- Number the positive nodes, compile the negative tree once, and recode
both onto a single ordinal alphabet. The same pair forces literal
complementarity for all posets of size less than the regular cap.
The extra outer formula also records the exact positive projection. -/
theorem fixed_numbered_pair_for_all_small_probes
    (count : ∃ f : Nat → M.Domain, Function.Surjective f)
    {w κ Ω Q F T e R X : M.Domain}
    (hw : M.IsOmega w) (wk : M.mem w κ) (reg : M.IsRegularCardinal I κ)
    (baire : Baire_d I w R) (p : M.IsCartesianProduct I Q w Ω)
    (space : Fseq_space_d I w Q F) (tree : Tree_d F T)
    (number : M.IsSetInjectionFromTo I e T w)
    (read : ∀ x, Fn0_d w w x → (Tp_projection_d I w w Q F T x ↔ M.mem x X)) :
    ∃ H B K V W : M.Domain, M.IsOrdinal H ∧ GroundPair Z w R X H B K V W ∧
      (∀ P U, M.CardinalLess I P κ → Cond_order_d M P U P → QComplements (M:=M) P U w B K V W) ∧
      (∀ (E : Structure.{u}) (CE : E.Models ZFC) (j : FullMap M E),
        let ZE := ZFC.models_zf_l CE
        let J := kp_pair_l (ZF.modelsKP ZE)
        (∀ x, Tp_projection_d J (j.map w) (j.map w) (j.map B) (j.map K) (j.map V) x ↔
          Tp_projection_d J (j.map w) (j.map w) (j.map Q) (j.map F) (j.map T) x) ∧
        (E.IsUncountableCardinal J (j.map w) (j.map κ) →
          ∀ x, Fn0_d (j.map w) (j.map w) x →
          (Tp_projection_d J (j.map w) (j.map w) (j.map B) (j.map K) (j.map W) x ↔
            ¬ Tp_projection_d J (j.map w) (j.map w) (j.map B) (j.map K) (j.map V) x))) := by
  obtain ⟨Y,G,S,q,fs,ts,sign⟩ := fixed_negative_tree_of_numbered_positive Z hw space tree number (κ := κ)
  let self := FullMap.identity M
  obtain ⟨H',B',K',g',f',o',b',k',intoκ,intoΩ⟩ :=
    exists_common_ordinal_alphabet (P:=Ω) CM hw reg.isCardinal.1
  obtain ⟨f₀,if₀⟩ := exists_coord_inj Z p b' intoκ
  obtain ⟨g₀,ig₀⟩ := exists_coord_inj Z q b' intoΩ
  obtain ⟨V',tV,nV,_⟩ := recode_tree_of_inj Z hw if₀ space k' tree
  obtain ⟨W',tW,nW,_⟩ := recode_tree_of_inj Z hw ig₀ fs k' ts
  have pos (E : Structure.{u}) (ZE : E.Models ZF) (j : FullMap M E) x :=
    recode_projection_image Z ZE j hw if₀ space k' tree nV x
  have minus (E : Structure.{u}) (CE : E.Models ZFC) (j : FullMap M E)
      (card : E.IsUncountableCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CE))) (j.map w) (j.map κ))
      x (fx : Fn0_d (j.map w) (j.map w) x) :=
    (recode_projection_image Z (ZFC.models_zf_l CE) j hw ig₀ fs k' ts nW x).trans
      ((sign E CE j card x fx).trans (not_congr (pos E (ZFC.models_zf_l CE) j x).symm))
  have pair : GroundPair Z w R X H' B' K' V' W' := by
    refine ⟨baire,b',k',tV,tW,fun x fx => ?_⟩
    have posx := (pos M Z self x).trans (read x fx)
    exact ⟨posx,(minus M CM self ⟨reg.isCardinal,wk⟩ x fx).trans (not_congr posx)⟩
  refine ⟨H',B',K',V',W',o',pair,?_,fun E CE j => ⟨pos E (ZFC.models_zf_l CE) j,minus E CE j⟩⟩
  intro P U small O
  apply (qComplements_iff P U w B' K' V' W').mpr
  intro b hb _
  let fields : Fin 5 → M.Domain := fun i => [w,B',K',V',W'].get i
  obtain ⟨τ,ck⟩ := Classical.axiomOfChoice (fun i : Fin 5 =>
    (zf_check_l M Z hb (fields i)).imp fun _ h => h.1)
  refine ⟨τ,ck,forces_countable CM O count complement_m complement_m_freeClosed τ
    (fun i => check_name_l M (check_range_l M Z) hb (ck i)) hb ?_⟩
  intro G gen gb ξ values
  let CE := preserves_zfc_l O CM gen
  let ZE := ZFC.models_zf_l CE
  obtain ⟨e,jc,jf,ji⟩ := check_map_l O Z gen gb
  let j : FullMap M (extension_l M Z P U P G) := ⟨e,ji,jf⟩
  have jg a := (gval_check_map_l O Z gen gb e jc a (e a)).mpr rfl
  have cap := checked_regular_of_small_probe CM hw wk reg O small gen j jg
  have card : (extension_l M Z P U P G).IsUncountableCardinal (kp_pair_l (ZF.modelsKP ZE)) (e w) (e κ) :=
    ⟨cap.isCardinal,j.mem.mpr wk⟩
  have same : ξ.bound = fun i => [e w,e B',e K',e V',e W'].get i :=
    funext (Fin.cases (qval_unique_l (values 0) (jc _ _ (ck 0)))
      (Fin.cases (qval_unique_l (values 1) (jc _ _ (ck 1)))
        (Fin.cases (qval_unique_l (values 2) (jc _ _ (ck 2)))
          (Fin.cases (qval_unique_l (values 3) (jc _ _ (ck 3)))
            (Fin.cases (qval_unique_l (values 4) (jc _ _ (ck 4))) (fun i => i.elim0))))))
  apply (complement_sat_l ZE ξ).mpr
  change Complement ZE ξ.bound
  rw [same]
  intro x fx
  have law := minus _ CE j card x fx
  exact ⟨fun hp hn => (law.mp hn) hp,fun hn =>
    Classical.byContradiction fun hp => hn (law.mpr hp)⟩

#print axioms checked_regular_of_small_probe
#print axioms fixed_numbered_pair_for_all_small_probes
end UltimateL.Intro.WeakCollapse
