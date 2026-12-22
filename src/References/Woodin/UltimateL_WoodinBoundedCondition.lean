import UltimateL_WoodinBoundedPairJoin

/-! A bounded-stage tree pair that covers the actual full extension
has lower names and one top-forcing condition that certifies totality
for these *same* names, not names picked anew in another universe. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Sealing.Levy.CheckedRows
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w α δ K₀ P₀ U₀ K P U F : M.Domain} {G : M.Domain → Prop}
  (low : Levy Z w α K₀ P₀ U₀) (high : Levy Z w δ K P U)
  (g : Generic_d M P U P G)
local_alias "H" => (fun p => M.mem p P₀ ∧ G p)
local_alias "D" => extension_l M Z P₀ U₀ P₀ H
local_alias "E" => extension_l M Z P U P G
local_alias "ZE" => preserves_zf_l (Levy.poset Z high) Z g
variable (h : Generic_d M P₀ U₀ P₀ H)
variable (j : FullMap M D) (jg : ∀ a, Gval_d M P₀ U₀ P₀ H a (j.map a))
variable (e : FullMap M E) (eg : ∀ a, Gval_d M P U P G a (e.map a))
variable (i : FullMap D E) (sq : ∀ a, i.map (j.map a) = e.map a)

section Literal
variable {GL : M.Domain → Prop}
variable (hl : Generic_d M P₀ U₀ P₀ GL)
  (jl : FullMap M (extension_l M Z P₀ U₀ P₀ GL))
  (jlg : ∀ a, Gval_d M P₀ U₀ P₀ GL a (jl.map a))
include low high g hl jlg eg in
private theorem literal_prefix (hw : M.IsOmega w) (oa : M.IsOrdinal α) (ad : M.MemberSubset α δ)
    (agree : ∀ p, GL p ↔ M.mem p P₀ ∧ G p) :
    ∃ k : FullMap (extension_l M Z P₀ U₀ P₀ GL) E, (∀ a, k.map (jl.map a) = e.map a) ∧
      ∀ x τ, Qval_d M P₀ U₀ P₀ GL τ x → Qval_d M P U P G τ (k.map x) := by
  obtain ⟨L,reg,edge⟩ := initial_embedding C low high oa ad hw
  have eq : Pull_generic_d M L G = GL := by
    funext p
    apply propext
    apply Iff.trans _ (agree p).symm
    exact ⟨fun ⟨q,pq,gq⟩ => let ⟨hp,e⟩ := (edge p q).mp pq; ⟨hp,e.symm ▸ gq⟩,
      fun ⟨hp,gp⟩ => ⟨p,(edge p p).mpr ⟨hp,rfl⟩,gp⟩⟩
  have lift := stage_extension_l (Levy.poset Z low) (Levy.poset Z high) Z reg g (eq.symm ▸ hl.inhabited)
  rw [eq] at lift
  obtain ⟨f,val,full,inj⟩ := lift
  let k : FullMap (extension_l M Z P₀ U₀ P₀ GL) E := ⟨f,inj,full⟩
  have keep x τ (vt : Qval_d M P₀ U₀ P₀ GL τ x) : Qval_d M P U P G τ (k.map x) :=
    val _ τ τ vt (nmap_identity_l Z (fun p q => (edge p q).trans
        (and_congr_right fun _ => eq_comm)) (qval_name_l vt))
  refine ⟨k,fun x => ?_,keep⟩
  obtain ⟨p,τ,hp,ck,vt⟩ := jlg x
  have gv : Gval_d M P U P G x (k.map (jl.map x)) := ⟨p,τ,((agree p).mp hp).2,ck,keep _ _ vt⟩
  exact gv.unique_l (Levy.poset Z high) Z g (eg x)

end Literal

variable {Q : M.Domain}

include low high g h jg eg sq in
/-- Source names all belong to the smaller forcing, even for trees
born there. The positive and negative trees are interpreted literally
by this tuple in *both* extensions. The actual generic supplies a
condition forcing the cover statement for this fixed tuple. -/
theorem bounded_named_cover_condition
    (hw : M.IsOmega w) (oa : M.IsOrdinal α) (ad : M.MemberSubset α δ)
    {T S : D.Domain} (tF : Tree_d (j.map F) T) (sF : Tree_d (j.map F) S)
    (total : Cr_tree_total_d ZE (fun n => [e.map w,e.map Q,e.map F,i.map T,i.map S].get n)) :
    let fields : Fin 5 → D.Domain := fun n => [j.map w,j.map Q,j.map F,T,S].get n
    ∃ (τ : Fin 5 → M.Domain) (p : M.Domain), G p ∧
      (∀ n, Qval_d M P₀ U₀ P₀ H (τ n) (fields n)) ∧
      (∀ n, Qval_d M P U P G (τ n) (i.map (fields n))) ∧
      Forces_d M P U P cr_tree_total_m ⟨τ,fun _ => w⟩ p := by
  intro fields
  obtain ⟨k,comp,keep⟩ := literal_prefix C low high g e eg h j jg hw oa ad (fun _ => Iff.rfl)
  have same {R : D.Domain} (tree : Tree_d (j.map F) R) : k.map R = i.map R := by
    apply ZE.1.eq_of_same_members; intro m
    have agree x (hx : D.mem x R) : k.map x = i.map x := by
      obtain ⟨z,_,rfl⟩ := (j.full F x).mp (tree.1 x hx)
      exact (comp z).trans (sq z).symm
    constructor
    · intro hm
      obtain ⟨x,hx,rfl⟩ := (k.full R m).mp hm
      exact (agree x hx).symm ▸ i.mem.mpr hx
    · intro hm
      obtain ⟨x,hx,rfl⟩ := (i.full R m).mp hm
      exact (agree x hx) ▸ k.mem.mpr hx
  have eq n : k.map (fields n) = i.map (fields n) :=
    Fin.cases ((comp w).trans (sq w).symm) (Fin.cases ((comp Q).trans (sq Q).symm)
      (Fin.cases ((comp F).trans (sq F).symm) (Fin.cases (same tF) (Fin.cases (same sF)
        (fun i => i.elim0))))) n
  obtain ⟨τ,lowVal⟩ := Classical.axiomOfChoice (fun n => (value_name_l (fields n)).imp (fun _ ht => ht.2))
  have val n := (eq n) ▸ keep (fields n) (τ n) (lowVal n)
  let η : Env E 5 := ⟨fun n => i.map (fields n),fun _ => e.map w⟩
  have fieldsEq : η.bound = fun n => [e.map w,e.map Q,e.map F,i.map T,i.map S].get n :=
    funext (Fin.cases (sq w) (Fin.cases (sq Q) (Fin.cases (sq F)
      (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))) 
  have sat := (cr_tree_total_sat_l ZE η).mpr (fieldsEq.symm ▸ total)
  obtain ⟨p,hp,forced⟩ := (forcing_closed_truth_l Z (Levy.poset Z high) g cr_tree_total_m
    cr_tree_total_m_freeClosed (⟨τ,fun _ => w⟩ : Env M 5) η val).mpr sat
  exact ⟨τ,p,hp,lowVal,val,forced⟩


/-- All full-collapse continuations that preserve the actual β-prefix
see the same lower trees as covering all their own reals. Their domains,
their reals and their ordinal branches need not agree with the original
full extension. The canonical map still preserves *all* smaller names. -/
def PersistentCover (Pβ : M.Domain) (T S : D.Domain) : Prop :=
  ∀ (G' : M.Domain → Prop) (g' : Generic_d M P U P G'),
    (∀ p, M.mem p Pβ → (G p ↔ G' p)) →
    let E' := extension_l M Z P U P G'
    let W := preserves_zf_l (Levy.poset Z high) Z g'
    ∃ k : FullMap D E',
      (∀ x τ, Qval_d M P₀ U₀ P₀ H τ x → Qval_d M P U P G' τ (k.map x)) ∧
      (∀ x, Gval_d M P U P G' x (k.map (j.map x))) ∧
      Cr_tree_total_d W (fun n => [k.map (j.map w),k.map (j.map Q),k.map (j.map F),k.map T,k.map S].get n)

include low high g h jg eg sq in
theorem named_cover_persists (hw : M.IsOmega w) (aδ : M.mem α δ) (wδ : M.mem w δ)
    (reg : M.IsRegularCardinal I δ) (sl : M.IsStrongLimitCardinal I δ)
    {T S : D.Domain} (tF : Tree_d (j.map F) T) (sF : Tree_d (j.map F) S)
    (total : Cr_tree_total_d ZE (fun n => [e.map w,e.map Q,e.map F,i.map T,i.map S].get n)) :
    ∃ β, M.mem β δ ∧ M.MemberSubset α β ∧
      ∃ Kβ Pβ Uβ, Levy Z w β Kβ Pβ Uβ ∧ PersistentCover C high j (Q := Q) (F := F) Pβ T S := by
  let fields : Fin 5 → D.Domain := fun n => [j.map w,j.map Q,j.map F,T,S].get n
  obtain ⟨τ,p,gp,sv,_,force⟩ := bounded_named_cover_condition C low high g h j jg e eg i sq
    hw (sl.1.1.mem aδ) (sl.1.1.transitive.memberSubset aδ) tF sF total
  obtain ⟨β,bδ,ab,whereP⟩ := condition_after_cut C high hw wδ reg sl aδ (g.proper p gp).1
  obtain ⟨Kb,Pb,Ub,lb⟩ := levy_exists Z w β
  obtain ⟨L,emb,edge⟩ := initial_embedding C low lb (sl.1.1.mem aδ) ab hw
  have inc {q} (hq : M.mem q P₀) := (emb.domain q q ((edge q q).mpr ⟨hq,rfl⟩)).2.2.1
  refine ⟨β,bδ,ab,Kb,Pb,Ub,lb,fun G' g' same => ?_⟩
  have agree q : H q ↔ M.mem q P₀ ∧ G' q :=
    and_congr_right (fun hp => same q (inc hp))
  let E' := extension_l M Z P U P G'
  let W := preserves_zf_l (Levy.poset Z high) Z g'
  obtain ⟨q,gq⟩ := g'.inhabited
  obtain ⟨k,ck,full,inj⟩ := check_map_l (Levy.poset Z high) Z g' gq
  let e' : FullMap M E' := ⟨k,inj,full⟩
  have gr x : Gval_d M P U P G' x (e'.map x) :=
    (gval_check_map_l (Levy.poset Z high) Z g' gq k ck x (k x)).mpr rfl
  obtain ⟨i',comp,keep⟩ := literal_prefix C low high g' e' gr h j jg hw
    (sl.1.1.mem aδ) (sl.1.1.transitive.memberSubset aδ) agree
  have gp' := (same p (whereP Kb Pb Ub lb)).mp gp
  let η : Env E' 5 := ⟨fun n => i'.map (fields n),fun _ => e'.map w⟩
  have hv n : Qval_d M P U P G' (τ n) (η.bound n) := keep _ _ (sv n)
  have sat := (forcing_closed_truth_l Z (Levy.poset Z high) g' cr_tree_total_m cr_tree_total_m_freeClosed
    (⟨τ,fun _ => w⟩ : Env M 5) η hv).mp ⟨p,gp',force⟩
  have vals : η.bound = fun n => [i'.map (j.map w),i'.map (j.map Q),i'.map (j.map F),i'.map T,i'.map S].get n :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun n => n.elim0))))))
  exact ⟨i',keep,fun x => (comp x).symm ▸ gr x,vals ▸ (cr_tree_total_sat_l W η).mp sat⟩

end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
