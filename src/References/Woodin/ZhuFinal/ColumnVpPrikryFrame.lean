import ColumnVpPrikryCanonicalPresRead
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.HODSeat.UBScaleSource YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate PrikryWholeTree / prikryWholeTree_m (F t C) in M :=
  ⟪∀s,s∈C↔s∈F∧(s⊆t∨t⊆s)⟫
include Z in
theorem prikry_whole_tree_canonical {w F X U t : M.Domain}
    (hw : M.IsOmega w) (space : Fseq_space_d J w X F)
    (ult : Maximal_d (ℳ:=M) X U) (tf : M.mem t F) :
    ∃ C,PrikryWholeTree (M:=M) F t C∧MathiasTree Z w F X U t C := by
  obtainₛ C,cr := ⟪s∈F | s⊆t∨t⊆s⟫
  refine ⟨C,cr,tf,(cr t).mpr ⟨tf,.inl (fun _ h=>h)⟩,fun s sc=>(cr s).mp sc,?_,?_⟩
  · intro s sc q qf qs
    obtain ⟨sf,comp⟩ := (cr s).mp sc
    exact (cr q).mpr ⟨qf,comp.elim (fun st=>.inl (fun z zq=>st z (qs z zq))) (fun ts=>word_prefix_comparable Z hw space qf tf sf qs ts)⟩
  · intro s sc ts
    refine ⟨X,ult.1.2.1,fun x=>⟨?_,fun h=>h.1⟩⟩
    intro xx
    obtain ⟨n,nw,sf⟩ := (space s).mp ((cr s).mp sc).1
    obtain ⟨v,vF,e⟩ := arena_move_exists Z hw space nw sf xx
    exact ⟨xx,v,(cr v).mpr ⟨vF,.inr (fun z zt=>e.subset_l J z (ts z zt))⟩,vF,e⟩

include Z in
theorem prikry_whole_tree_ob {F t C O : M.Domain}
    (of' : Ob_d O F) (ot : Ob_d O t) (law : PrikryWholeTree (M:=M) F t C) :
    Ob_d O C := by
  let φ : UnarySchema 2 := ⟨closedₛ prikryWholeTree_m (.bound 1) (.bound 2) .newest⟩
  let ρ : Env M 2 := ⟨fun i=>[F,t].get i,fun _=>O⟩
  apply ob_closed_l Z O φ ρ (Fin.cases of' (Fin.cases ot (fun i=>i.elim0)))
  intro A
  have read : φ.denote ρ A↔PrikryWholeTree (M:=M) F t A := by
    simp only [φ,schema_eval,prikryWholeTree_sat_l]
    rfl
  exact read.trans ⟨fun h=>Z.1.eq_of_same_members _ _ (fun s=>(h s).trans (law s).symm),fun eq=>eq.symm ▸ law⟩

noncomputable def VpBadFormulaName_d (P L b α u v a h τ : M.Domain) : Prop :=
  PrikryFormulaName prikryOutsideFormula P L b α (⟨fun i=>[u,v,a,h].get i,fun _=>P⟩ : Env M 4) τ

noncomputable def vpBadFormulaName_m {n} (P L b α u v a h τ : Term n) : Formula 1 n :=
  prikryFormulaName_m prikryOutsideFormula P L b α (fun i=>[u,v,a,h].get i) τ

include Z in
theorem prikry_formula_name_env {φ : Formula 1 5} (cl : φ.FreeClosed)
    {P L b α τ : M.Domain} (e f : Env M 4) (eq : ∀ i,e.bound i=f.bound i) :
    PrikryFormulaName φ P L b α e τ↔PrikryFormulaName φ P L b α f τ := by
  unfold PrikryFormulaName
  refine forall_congr' fun q=>iff_congr Iff.rfl ?_
  refine exists_congr fun i=>and_congr_right fun _=>exists_congr fun r=>and_congr_right fun _=>
    exists_congr fun s=>and_congr_right fun _=>and_congr_right fun _=>?_
  exact forces_env_l Z.1 φ cl _ _ (Fin.cases rfl eq) r

include Z in
theorem vp_bad_formula_name_sat_l {n} (ρ : Env M n) (P L b α u v a h τ : Term n) :
    Formula.satisfies ρ (vpBadFormulaName_m P L b α u v a h τ)↔
      VpBadFormulaName_d (M:=M) (P.eval ρ) (L.eval ρ) (b.eval ρ) (α.eval ρ)
        (u.eval ρ) (v.eval ρ) (a.eval ρ) (h.eval ρ) (τ.eval ρ) := by
  exact (prikryFormulaName_sat_l Z prikryOutsideFormula ρ P L b α (fun i=>[u,v,a,h].get i) τ).trans
    (prikry_formula_name_env Z prikryOutsideFormula_closed _ _
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0))))))

@[simp] theorem vpBadFormulaName_m_freeClosed {n} (P L b α u v a h τ : Term n)
    (pcl : P.freeSupport=[]) (lcl : L.freeSupport=[]) (bcl : b.freeSupport=[])
    (acl : α.freeSupport=[]) (ucl : u.freeSupport=[]) (vcl : v.freeSupport=[])
    (ale : a.freeSupport=[]) (hcl : h.freeSupport=[]) (tcl : τ.freeSupport=[]) :
    (vpBadFormulaName_m P L b α u v a h τ).FreeClosed :=
  prikry_formula_name_closed prikryOutsideFormula_closed P L b α u v a h τ pcl lcl bcl acl ucl vcl ale hcl tcl

set_predicate_rule vpBadFormulaNameRule := vp_bad_formula_name_sat_l

set_predicate PrikryCanonicalFrame / prikryCanonicalFrame_m (w F X U P L b g s O α V) in M using Z,Z.1,J :=
  ⟪∃ C H a v h τ Y D,PrikryWholeTree(F,s,C) ∧ PrikryGroundODCut(O,α,H) ∧
    Check_d(b,O,a)∧Check_d(b,α,v)∧Check_d(b,H,h)∧
    vp_bad_formula_name_sat_l(P,L,b,α,a,g,v,h,τ)∧
    PrikryPureVoteSet(w,F,X,U,P,L,b,τ,s,C,α,Y)∧
    (∀q,q∈D↔q∈P∧PrikryBitsDecided(α,P,L,b,τ,q,Y))∧PrikryPureUnion(w,F,X,U,C,D,s,V)⟫

include Z in
theorem prikry_canonical_frame_unique {w F X U P L b g s O α V W : M.Domain}
    (left : PrikryCanonicalFrame Z w F X U P L b g s O α V)
    (right : PrikryCanonicalFrame Z w F X U P L b g s O α W) : V=W := by
  obtain ⟨C,H,a,v,h,τ,Y,D,cr,hr,ca,cv,ch,law,vote,dr,vr⟩ := left
  obtain ⟨C',H',a',v',h',τ',Y',D',cr',hr',ca',cv',ch',law',vote',dr',vr'⟩ := right
  obtain rfl := Z.1.eq_of_same_members C C' (fun s=>(cr s).trans (cr' s).symm)
  obtain rfl := Z.1.eq_of_same_members H H' (fun y=>(hr y).trans (hr' y).symm)
  obtain rfl := check_unique_l M Z.1 (check_ind_l M Z) b O a a' ca ca'
  obtain rfl := check_unique_l M Z.1 (check_ind_l M Z) b α v v' cv cv'
  obtain rfl := check_unique_l M Z.1 (check_ind_l M Z) b H h h' ch ch'
  obtain rfl := Z.1.eq_of_same_members τ τ' (fun q=>(law q).trans (law' q).symm)
  obtain rfl := Z.1.eq_of_same_members Y Y' (fun i=>(vote i).trans (vote' i).symm)
  obtain rfl := Z.1.eq_of_same_members D D' (fun q=>(dr q).trans (dr' q).symm)
  exact prikry_pure_union_unique Z vr vr'

#print axioms prikry_canonical_frame_unique
end UltimateL.RouteCol
