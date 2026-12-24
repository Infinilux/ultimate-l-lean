import UltimateL_WoodinGHSteelSignedBranchPool
import UltimateL_WoodinGHSteelTowerPruneImage

/-! Steel DMT §3.1: remove the small-alphabet premise at the same
Woodin. The common tower name family is chosen before any generic. -/
namespace UltimateL.Intro.WeakCollapse.ReflectingMeasures
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open UltimateL.Sealing
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z

set_option maxHeartbeats 2200000 in
/-- The two restricted, literally δ-alphabet trees cover in every
actual Q<δ extension and never acquire new ground projections. -/
theorem steel_prune_countable_tower_cover
    {w δ V P U Γ Y H T S : M.Domain} (hw : M.IsOmega w) (wd : Woodin_d I δ)
    (rank : V_d I δ V) (car : Ct_carrier_d I w V P)
    (order : ∀ a b, Entry_d M a b U ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
    (pair : M.IsCartesianProduct I Y w Γ) (hs : Fseq_space_d I w Y H)
    (Ttree : Tree_d H T) (Stree : Tree_d H S) (nonempty : ∃ x, M.mem x Γ)
    (oldSep : Separated Z w Y H T S)
    (cover : Cr_force_cover_d (M:=M) P U w Y H T S)
    (count : ∃ f : Nat → M.Domain, Function.Surjective f) :
    ∃ Q F A B, M.IsCartesianProduct I Q w δ ∧ Fseq_space_d I w Q F ∧
      Tree_d F A ∧ Tree_d F B ∧ Separated Z w Q F A B ∧
      Cr_force_cover_d (M:=M) P U w Q F A B ∧
      ∀ x, Fn0_d w w x →
        (Tp_projection_d I w w Q F A x ↔ Tp_projection_d I w w Y H T x) ∧
        (Tp_projection_d I w w Q F B x ↔ Tp_projection_d I w w Y H S x) := by
  let O := ct_order_l Z car order
  have wd0 := wd
  obtain ⟨ω,_,hω,wδ,reg,strong,_,_⟩ := wd0
  have eq := hω.eq_l Z.1 hw
  subst ω
  have inf : M.IsInfiniteCardinal I w δ :=
    ⟨reg.isCardinal,ZF.exists_inclusionInjection Z I (reg.isCardinal.1.transitive.memberSubset wδ)⟩
  obtain ⟨f,fe⟩ := ZFC.inaccessible_enumeration_l I C hw wδ reg strong rank
  obtainₛ f',fi := ⟪invₛ(f)⟫ via fe
  obtain ⟨g,gi⟩ := ZF.exists_inclusionInjection Z I (fun p pp => ((car p).mp pp).1.1)
  have ps := ZF.exists_compositionInjection Z I gi fi.1
  obtain ⟨A,asz,Aname,Avalue⟩ := steel_ct_real_name_cover C hw wd rank car order
  obtain ⟨b,bp,top⟩ := ct_top_l C hw reg.isLimitOrdinal rank car order
  obtain ⟨c,cw,_,_⟩ := zf_check_l M Z bp w
  obtain ⟨d,cd,_,_⟩ := zf_check_l M Z bp Y
  obtain ⟨h,ch,_,_⟩ := zf_check_l M Z bp H
  obtain ⟨t,ct,_,_⟩ := zf_check_l M Z bp T
  obtain ⟨s,cs,_,_⟩ := zf_check_l M Z bp S
  obtain ⟨N,ns,types,found⟩ := steel_tower_signed_branch_rows C O bp count top cw cd ch ct cs cover
    hw inf asz ps Aname
  obtain ⟨L,Lsub,small,land⟩ := steel_branch_abc_bound C hw inf O bp ps ns types
  obtain ⟨Q,m,qp,fm,keep,hit⟩ := steel_letter_recode Z pair Lsub small nonempty
  obtain ⟨F,fs⟩ := ZF.fseq_space_exists_l I Z hw Q
  obtain ⟨A₀,ta⟩ := tr_pull_exists_l I Z m F T
  obtain ⟨B₀,sb⟩ := tr_pull_exists_l I Z m F S
  have aTree := ta.tree_l I Z fm fs hs Ttree
  have bTree := sb.tree_l I Z fm fs hs Stree
  have oldT x := (steel_recode_project_image Z C (FullMap.identity M) hw qp fs hs fm keep hit ta x).1
  have oldS x := (steel_recode_project_image Z C (FullMap.identity M) hw qp fs hs fm keep hit sb x).1
  have sep : Separated Z w Q F A₀ B₀ :=
    fun x fx a b => oldSep x fx (oldT x a) (oldS x b)
  have covers {G} (g : Generic_d M P U P G)
      (e : FullMap M (extension_l M Z P U P G))
      (ground : ∀ z, Gval_d M P U P G z (e.map z)) :
      Cr_tree_total_d (preserves_zf_l O Z g) (fun i => [e.map w,e.map Q,e.map F,e.map A₀,e.map B₀].get i) := by
    let CE := preserves_zfc_l O C g
    let ZE := ZFC.models_zf_l CE
    let J := kp_pair_l (ZF.modelsKP ZE)
    intro x fx
    obtain ⟨τ,τa,vx⟩ := Avalue g e ground x fx
    obtain ⟨l,a,v,ln,laf,ga,β,val,sgn⟩ := found g e ground τ x τa vx fx
    have gb := g.upward a b ga bp (top a (g.proper _ ga).1)
    have lift {T₀ : M.Domain} (rr : SteelSignedBranch ZE (e.map w) (e.map Y) (e.map H) (e.map T₀) x β) :
        ∃ β, (extension_l M Z P U P G).IsSetFunctionFromTo J β (e.map w) (e.map L) ∧
          Branch_d (e.map H) (e.map T₀) β ∧
          (extension_l M Z P U P G).IsLeftFunctionProjection J x β (e.map w) (e.map w) := by
      obtain ⟨bf,br,bx⟩ := rr
      have fn := steel_actual_branch_letters C O g gb land ga ln laf e ground val
        (fn0_of_function_l (ZF.modelsKP ZE) bf)
      exact ⟨β,fn0_function_l (ZF.modelsKP ZE) fn,br,bx⟩
    exact sgn.imp
      (fun pos => (steel_recode_project_image Z CE e hw qp fs hs fm keep hit ta x).2 (lift pos))
      (fun neg => (steel_recode_project_image Z CE e hw qp fs hs fm keep hit sb x).2 (lift neg))
  obtain ⟨enum,onto⟩ := count
  have newCover : Cr_force_cover_d (M:=M) P U w Q F A₀ B₀ := by
    intro p pp pn
    let fields : Fin 5 → M.Domain := fun i => [w,Q,F,A₀,B₀].get i
    obtain ⟨τ,check⟩ := Classical.axiomOfChoice (fun i =>
      (zf_check_l M Z pp (fields i)).imp fun _ h => h.1)
    have names i : Name_d M P (τ i) := check_name_l M (check_range_l M Z) pp (check i)
    refine ⟨τ,check,forces_countable_l O Z enum onto cr_tree_total_m cr_tree_total_m_freeClosed
      ⟨τ,fun _ => p⟩ names pp pn ?_⟩
    intro G g gp ρ vals
    let CE := preserves_zfc_l O C g
    let ZE := ZFC.models_zf_l CE
    obtain ⟨e,chk,full,inj⟩ := check_map_l O Z g gp
    have ground a := (gval_check_map_l O Z g gp e chk a (e a)).mpr rfl
    have same i : ρ.bound i = e (fields i) := qval_unique_l (vals i) (chk _ _ (check i))
    have eq : ρ.bound = fun i => [e w,e Q,e F,e A₀,e B₀].get i :=
      funext (Fin.cases (same 0) (Fin.cases (same 1) (Fin.cases (same 2)
        (Fin.cases (same 3) (Fin.cases (same 4) (fun i => i.elim0))))))
    exact (cr_tree_total_sat_l ZE ρ).mpr (eq.symm ▸ covers g ⟨e,inj,full⟩ ground)
  have bn : b ≠ P := fun eq => KP.mem_irrefl_d K P (eq ▸ bp)
  obtain ⟨G,g,gb⟩ := internal_generic_l O enum onto bp bn
  let ZE := preserves_zf_l O Z g
  obtain ⟨e,ec,ef,ei⟩ := check_map_l O Z g gb
  have eg a := (gval_check_map_l O Z g gb e ec a (e a)).mpr rfl
  have wE := image_omega_kp_l e ei ef Z (ZF.modelsKP ZE) hw
  refine ⟨Q,F,A₀,B₀,qp,fs,aTree,bTree,sep,newCover,fun x fx => ?_⟩
  have fn := fn0_function_l K fx
  have xe := (fe_fn_image_l Z.1 ZE.1 e ei ef _ _ _).mp fx
  have total := covers g ⟨e,ei,ef⟩ eg (e x) xe
  have either : Tp_projection_d I w w Q F A₀ x ∨ Tp_projection_d I w w Q F B₀ x :=
    total.imp (tp_projection_reflect_l Z ZE e ei ef hw wE (ZFC.dc_l I C hw) qp fs aTree fn)
      (tp_projection_reflect_l Z ZE e ei ef hw wE (ZFC.dc_l I C hw) qp fs bTree fn)
  exact ⟨⟨oldT x,fun ht => either.resolve_right (fun sr => oldSep x fx ht (oldS x sr))⟩,
    ⟨oldS x,fun ht => either.resolve_left (fun sr => oldSep x fx (oldT x sr) ht)⟩⟩

/-- The checked §3.1 conclusion over arbitrary original alphabets.
Both signs have genuine high weak homogeneous data in the same ground. -/
theorem steel_weak_pair_of_any_tower_cover
    {w δ V P U Γ Y H T S : M.Domain} (hw : M.IsOmega w) (wd : Woodin_d I δ)
    (rank : V_d I δ V) (car : Ct_carrier_d I w V P)
    (order : ∀ a b, Entry_d M a b U ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
    (pair : M.IsCartesianProduct I Y w Γ) (hs : Fseq_space_d I w Y H)
    (Ttree : Tree_d H T) (Stree : Tree_d H S) (nonempty : ∃ x, M.mem x Γ)
    (oldSep : Separated Z w Y H T S) (cover : Cr_force_cover_d (M:=M) P U w Y H T S)
    (count : ∃ f : Nat → M.Domain, Function.Surjective f) :
    ∃ Q F A B, M.IsCartesianProduct I Q w δ ∧ Fseq_space_d I w Q F ∧
      (∀ η, M.mem η δ → WeakData Z w η δ Q F A ∧ WeakData Z w η δ Q F B) ∧
      ∀ x, Fn0_d w w x →
        (Tp_projection_d I w w Q F A x ↔ Tp_projection_d I w w Y H T x) ∧
        (Tp_projection_d I w w Q F B x ↔ Tp_projection_d I w w Y H S x) := by
  obtain ⟨Q,F,A,B,qp,fs,_,_,sep,cov,eq⟩ :=
    steel_prune_countable_tower_cover C hw wd rank car order pair hs Ttree Stree nonempty oldSep cover count
  exact ⟨Q,F,A,B,qp,fs,fun η ηδ =>
    woodin_weak_pair_of_tower_cover C wd hw ηδ qp fs sep rank car order cov,eq⟩

#print axioms steel_weak_pair_of_any_tower_cover
end UltimateL.Intro.WeakCollapse.ReflectingMeasures
