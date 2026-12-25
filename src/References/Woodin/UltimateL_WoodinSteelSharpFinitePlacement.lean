import YesMetaZFC.Model.SetTheory.EM.BlueprintTailSupport
/-! Finite placements for the ordinary-sharp limit cut.  Ordinal labels
already occurring before β are assigned the consecutive first measured
markers. Any additional marked support below Hω can therefore be fitted
strictly after these labels and below β. No ambient ω-standardness. -/
namespace UltimateL.Intro.RankMarker.SteelCaseTwo
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal LargeCardinal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
abbrev Os (M : Structure.{0}) (α : M.Domain) := {x // M.mem x α}

include Z in
private theorem cut_index {α} (oa : M.IsOrdinal α) {b : List (Os M α)}
    (sorted : b.Pairwise (fun x y => M.mem x.val y.val)) (i j : Fin b.length) :
    M.mem (b.get i).val (b.get j).val ↔ i<j := by
  have lt k l (kl : k<l) : M.mem (b.get k).val (b.get l).val :=
    (List.pairwise_iff_getElem.mp sorted) k.val l.val k.isLt l.isLt kl
  refine ⟨fun p => ?_,lt i j⟩
  rcases Nat.lt_trichotomy i.val j.val with h|h|h
  · exact h
  · obtain rfl := Fin.ext h
    exact ((KP.mem_irrefl_d K _) p).elim
  · exact ((KP.mem_irrefl_d K _) ((oa.mem (b.get j).property).transitive _ p _ (lt j i h))).elim

include Z in
private theorem bound_head {α β} (lim : M.IsLimitOrdinal β) (s : List (Os M α)) :
    ∃ d, M.mem d β ∧ ∀ a ∈ s, M.mem a.val β → M.mem a.val d := by
  induction s with
  | nil => obtain ⟨d,hd⟩ := lim.2.1; exact ⟨d,hd,by simp⟩
  | cons a l ih =>
    obtain ⟨d,db,lt⟩ := ih
    by_cases ab : M.mem a.val β
    · have up (e) (eb : M.mem e β) (de : d=e ∨ M.mem d e) (ae : a.val=e ∨ M.mem a.val e) : ∃ d, M.mem d β ∧ ∀ v ∈ a::l, M.mem v.val β → M.mem v.val d := by
        obtain ⟨h,hb,eh⟩ := lim.2.2 e eb
        have into {x} (xe : x=e ∨ M.mem x e) : M.mem x h :=
          xe.elim (fun x => x.symm ▸ eh) (fun x => (lim.1.mem hb).transitive e eh _ x)
        exact ⟨h,hb,fun v (hv : v ∈ a::l) vb => (List.mem_cons.mp hv).elim
          (fun h => h.symm ▸ into ae) (fun h => (lim.1.mem hb).transitive _ (into de) _ (lt v h vb))⟩
      rcases lim.1.compare_eq_l Z.1 ab db with eq|ad|da
      · exact (up d db (.inl rfl) (.inl eq))
      · exact (up d db (.inl rfl) (.inr ad))
      · exact (up a.val ab (.inr da) (.inl rfl))
    · refine ⟨d,db,?_⟩
      intro v h vb
      rcases List.mem_cons.mp h with rfl|h
      · exact (ab vb).elim
      · exact lt v h vb

/- The gap clause is solely an order statement: all additional early
measured markers lie in the one interval (head, β). -/
structure FiniteCut (M : Structure.{0}) {α κ : M.Domain} (s : List (Os M α))
    (β : M.Domain) (L : M.Domain) (f : Os M α→Os M κ) : Prop where
  mono : ∀ a b, a∈s → b∈s → (M.mem (f a).val (f b).val ↔ M.mem a.val b.val)
  old : ∀ a, a∈s → (M.mem (f a).val L ↔ M.mem a.val β)
  gap : ∀ b, M.mem b.val L → (¬∃ a, a∈s ∧ f a=b) →
    ∀ a, a∈s → (M.mem (f a).val b.val ↔ M.mem a.val β)

include Z in
set_option maxHeartbeats 5500000 in
theorem extend_finite_cut {α κ β L} {s : List (Os M α)} {f : Os M α→Os M κ}
    (oa : M.IsOrdinal α) (ok : M.IsOrdinal κ) (lim : M.IsLimitOrdinal β) (βa : M.mem β α)
    (cht : FiniteCut M s β L f) (q : List (Os M κ)) (ql : ∀ b ∈ q, M.mem b.val L) :
    ∃ g : Os M κ → Os M α, (∀ a ∈ s, g (f a)=a) ∧ (∀ b∈q, M.mem (g b).val β) ∧
      ∀ i j, (i∈q ∨ ∃ a, a∈s ∧ f a=i) → (j∈q ∨ ∃ a, a∈s ∧ f a=j) →
      M.mem i.val j.val → M.mem (g i).val (g j).val := by
  classical
  let Old (b : Os M κ) := ∃ a, a∈s ∧ f a=b
  obtain ⟨b,sort,cover⟩ := wt_ordinal_sort_l Z.1 ok q
  obtain ⟨d,db,allHead⟩ := bound_head Z lim s
  obtain ⟨v,start,bound,rise⟩ := em_tail_exists_l (fun i ib => lim.1.mem ib) lim.2.2 b.length db
  let fresh (i : Fin b.length) : Os M α := ⟨v i.castSucc,oa.transitive β βa _ (bound _)⟩
  have prior (a) (ats : a∈s) (ab : M.mem a.val β) i : M.mem a.val (fresh i).val := by
    change M.mem a.val (v i.castSucc)
    have ad := allHead a ats ab
    by_cases e : i.castSucc=0
    · simpa only [e,start] using ad
    · have lt : (0 : Fin (b.length+1))<i.castSucc := Nat.pos_of_ne_zero (fun h => e (Fin.ext h))
      exact (lim.1.mem (bound _)).transitive _ (rise _ _ lt) _ (start.symm ▸ ad)
  let g (x : Os M κ) : Os M α := if h : Old x then Classical.choose h else
    if k : x∈b then fresh (Classical.choose (List.get_of_mem k)) else ⟨β,βa⟩
  have back a (ha : a∈s) : g (f a)=a := by
    have old : Old (f a) := ⟨a,ha,rfl⟩
    obtain ⟨hs,eq⟩ := Classical.choose_spec old
    let c := Classical.choose old
    change c∈s at hs
    change f c=f a at eq
    have ce : c=a := by
      rcases oa.compare_eq_l Z.1 c.property a.property with same|lt|lt
      · exact Subtype.ext same
      · exact ((KP.mem_irrefl_d K _) (eq ▸ (cht.mono c a hs ha).mpr lt)).elim
      · exact ((KP.mem_irrefl_d K _) (eq ▸ (cht.mono a c ha hs).mpr lt)).elim
    simpa only [g,dite_eq_left old] using ce
  have newval {x : Os M κ} (xn : ¬Old x) (xq : x∈q) :
      ∃ i : Fin b.length, b.get i=x ∧ g x=fresh i := by
    have xb := (cover x).mpr xq
    exact ⟨Classical.choose (List.get_of_mem xb),Classical.choose_spec (List.get_of_mem xb),
      by simp only [g,dite_eq_right xn,dite_eq_left xb]⟩
  refine ⟨g,back,?_,?_⟩
  · intro i iq
    by_cases h : Old i
    · obtain ⟨a,ha,rfl⟩ := h
      exact (back a ha).symm ▸ (cht.old a ha).mp (ql _ iq)
    · obtain ⟨x,_,e⟩ := newval h iq
      exact e.symm ▸ bound x.castSucc
  · intro i j hi hj lt
    by_cases oi : Old i
    · obtain ⟨i,si,rfl⟩ := oi
      rw [back i si]
      by_cases oj : Old j
      · obtain ⟨j,sj,rfl⟩ := oj
        rw [back j sj]
        exact (cht.mono i j si sj).mp lt
      · have jq := hj.resolve_right oj
        obtain ⟨v,_,eq⟩ := newval oj jq
        rw [eq]
        exact prior i si ((cht.gap j (ql j jq) oj i si).mp lt) v
    · have iq := hi.resolve_right oi
      obtain ⟨u,ui,ei⟩ := newval oi iq
      rw [ei]
      by_cases oj : Old j
      · obtain ⟨a,ha,rfl⟩ := oj
        rw [back a ha]
        have notHead (ab : M.mem a.val β) : False :=
          (KP.mem_irrefl_d K _) ((ok.mem i.property).transitive _ ( (cht.gap i (ql i iq) oi a ha).mpr ab) _ lt)
        rcases oa.compare_eq_l Z.1 βa a.property with eq|ba|ab
        · exact eq ▸ bound u.castSucc
        · exact (oa.mem a.property).transitive _ ba _ (bound u.castSucc)
        · exact (notHead ab).elim
      · have jq := hj.resolve_right oj
        obtain ⟨v,vj,ej⟩ := newval oj jq
        rw [ej]
        have uv := (cut_index Z ok sort u v).mp (ui.symm ▸ vj.symm ▸ lt)
        exact rise u.castSucc v.castSucc uv

include Z in
set_option maxHeartbeats 6000000 in
theorem consecutive_cut_placement {w α β κ H e h L} (hw : M.IsOmega w)
    (oa : M.IsOrdinal α) (lim : M.IsLimitOrdinal κ) (wk : M.mem w κ) (βa : M.mem β α)
    (enum : M.IsSetFunctionFromTo I e κ H) (inc : M.IsIncreasingOrdinalSequence I e κ)
    (cap : M.MemberSubset H κ) (edge : Rd_entry_d w h e) (early : Bp_initial_d I e w L)
    (p : List (Os M α)) : ∃ f : Os M α→Os M κ,
      (f ⟨β,βa⟩).val=h ∧ (∀ a, M.mem (f a).val H) ∧ FiniteCut M (⟨β,βa⟩ :: p) β L f := by
  classical
  let β' : Os M α := ⟨β,βa⟩
  let S := β' :: p
  obtain ⟨b,sort,cover⟩ := wt_ordinal_sort_l Z.1 oa S
  have βS : β'∈S := List.mem_cons_self ..
  let choosePos (a : Os M α) :=
    if a' : a∈b then Classical.choose (List.get_of_mem a') else
      Classical.choose (List.get_of_mem ((cover β').mpr βS))
  have locate a (am : a∈S) : b.get (choosePos a)=a := by
    have ab := (cover a).mpr am
    simpa only [choosePos,dite_eq_left ab] using Classical.choose_spec (List.get_of_mem ab)
  have unique {i j : Fin b.length} (ij : b.get i=b.get j) : i=j := by
    rcases Nat.lt_trichotomy i.val j.val with h|h|h
    · exact ((KP.mem_irrefl_d K _) (ij ▸ (cut_index Z oa sort i j).mpr h)).elim
    · exact Fin.ext h
    · exact ((KP.mem_irrefl_d K _) (ij ▸ (cut_index Z oa sort j i).mpr h)).elim
  have inv j : choosePos (b.get j)=j := unique (locate _ ((cover _).mp (List.get_mem b j)))
  let m := choosePos β'
  have idxOrder a d (ha : a∈S) (hd : d∈S) :
      M.mem a.val d.val ↔ choosePos a<choosePos d := by
    simpa only [locate a ha,locate d hd] using cut_index Z oa sort (choosePos a) (choosePos d)
  obtain ⟨ns,num⟩ := wt_collect_l (fun i : Fin b.length => num_exists_l K i.val)
  obtain ⟨after,zero,tail,step⟩ := em_tail_exists_l (fun i h => lim.1.mem h) lim.2.2 b.length wk
  let k (i : Fin b.length) : Fin (b.length+1) := ⟨i.val-m.val,by have := i.isLt; omega⟩
  let idx (i : Fin b.length) := if i<m then ns i else after (k i)
  have zeroEq : k m=0 := Fin.ext (Nat.sub_self _)
  have at₀ : idx m=w := by simp [idx,zeroEq,zero]
  have nw i := num_mem_l Z.1 hw (num i)
  have wt (j : Fin (b.length+1)) : after j=w ∨ M.mem w (after j) := by
    by_cases hz : j=0
    · exact .inl (hz ▸ zero)
    · exact .inr (zero ▸ step 0 j (Nat.pos_of_ne_zero (fun jv => hz (Fin.ext jv))))
  have nb (i : Fin b.length) (j : Fin (b.length+1)) : M.mem (ns i) (after j) :=
    (wt j).elim (fun eq => eq.symm ▸ nw i) (fun lt => (lim.1.mem (tail j)).transitive _ lt _ (nw i))
  have idxκ i : M.mem (idx i) κ := by
    by_cases h : i<m
    · simpa only [idx,ite_eq_left h] using lim.1.transitive w wk _ (nw i)
    · simpa only [idx,ite_eq_right h] using tail (k i)
  have idxmono i j (ij : i<j) : M.mem (idx i) (idx j) := by
    by_cases im : i<m <;> by_cases jm : j<m
    · simpa only [idx,ite_eq_left im,ite_eq_left jm] using num_lt_l Z.1 (num i) (num j) ij
    · simpa only [idx,ite_eq_left im,ite_eq_right jm] using nb i (k j)
    · exact (im (Nat.lt_trans ij jm)).elim
    · have kl : k i < k j := by change i.val-m.val<j.val-m.val; change ¬i.val<m.val at im; change i.val<j.val at ij; omega
      simpa only [idx,ite_eq_right im,ite_eq_right jm] using step _ _ kl
  obtain ⟨v,vals⟩ := wt_collect_l (fun i => enum.2.2 (idx i) (idxκ i))
  let f (a : Os M α) : Os M κ := ⟨v (choosePos a),cap _ (vals _).1⟩
  have pos i j (ij : i<j) := inc.2 _ (idxκ i) _ (idxκ j) (idxmono i j ij) _ _ (vals i).2 (vals j).2
  have vr i j : M.mem (v i) (v j) ↔ i<j := by
    refine ⟨fun lt => ?_,pos i j⟩
    rcases Nat.lt_trichotomy i.val j.val with h|h|h
    · exact h
    · obtain rfl := Fin.ext h
      exact ((KP.mem_irrefl_d K _) lt).elim
    · exact ((KP.mem_irrefl_d K _) ((lim.1.mem (cap _ (vals j).1)).transitive _ lt _ (pos j i h))).elim
  have lift {i x j y} (ex : Rd_entry_d i x e) (ey : Rd_entry_d j y e) : M.mem x y ↔ M.mem i j := by
    have ik := enum.input_mem_of_pairMember ex
    have jk := enum.input_mem_of_pairMember ey
    refine ⟨fun xy => ?_,fun ij => inc.2 i ik j jk ij x y ex ey⟩
    rcases lim.1.compare_eq_l Z.1 ik jk with eq|lt|gt
    · exact ((KP.mem_irrefl_d K _) ((enum.1.2 j x y (eq ▸ ex) ey) ▸ xy)).elim
    · exact lt
    · exact ((KP.mem_irrefl_d K _) ((lim.1.mem (cap _ (enum.output_mem_of_pairMember ey))).transitive x xy y
        (inc.2 j jk i ik gt y x ey ex))).elim
  have eh a := (vals (choosePos a)).2
  have h₀ : (f β').val=h := enum.1.2 w _ _ (at₀ ▸ (vals m).2) edge
  have initial x (iread : ∃ i, Rd_entry_d i x e) : M.mem x L ↔ M.mem x h := by
    obtain ⟨i,ix⟩ := iread
    constructor
    · intro xL
      obtain ⟨z,zw,zx⟩ := (early x).mp xL
      exact (lift zx edge).mpr zw
    · exact fun xh => (early x).mpr ⟨i,(lift ix edge).mp xh,ix⟩
  refine ⟨f,h₀,fun a => (vals _).1,⟨fun a d ha hd =>
    (vr _ _).trans (idxOrder a d ha hd).symm,?_,?_⟩⟩
  · intro a ha
    exact (initial (f a).val ⟨_,eh a⟩).trans
      (h₀ ▸ (vr _ m).trans (idxOrder a β' ha βS).symm)
  · intro x xL outside a ha
    obtain ⟨n,nw',nv⟩ := (early x.val).mp xL
    have ne (a') (aS : a'∈S) : f a' ≠ x := fun eq => outside ⟨a',aS,eq⟩
    refine ⟨fun ax => ?_,fun ab => ?_⟩
    · have aL := (early (f a).val).mpr ⟨_,(hw.isOrdinal K).transitive n nw' _ ((lift (eh a) nv).mp ax),eh a⟩
      have ah := (initial (f a).val ⟨_,eh a⟩).mp aL
      have bm : v m=h := h₀
      rw [←bm] at ah
      exact (idxOrder a β' ha βS).mpr ((vr _ m).mp ah)
    · have am : choosePos a < m := (idxOrder a β' ha βS).mp ab
      have numA : Num_d (choosePos a).val (idx (choosePos a)) := by
        simpa only [idx,ite_eq_left am] using num (choosePos a)
      apply (lift (eh a) nv).mpr
      rcases lim.1.compare_eq_l Z.1 (idxκ (choosePos a)) (lim.1.transitive w wk n nw') with eq|lt|gt
      · exact (ne a ha (Subtype.ext (enum.1.2 n _ _ (eq ▸ eh a) nv))).elim
      · exact lt
      · obtain ⟨j,jn⟩ := (num_members_l Z.1 numA).mp gt
        let j' : Fin b.length := ⟨j.val,Nat.lt_trans j.isLt (choosePos a).isLt⟩
        have jm : j'<m := Nat.lt_trans j.isLt am
        have nu : idx j'=n := by
          simpa only [idx,ite_eq_left jm] using num_unique_l Z.1 (num j') jn
        have e' : (f (b.get j')).val=x.val := by
          change v (choosePos (b.get j'))=x.val
          rw [inv]
          exact enum.1.2 n _ _ (nu ▸ (vals j').2) nv
        exact (ne _ ((cover _).mp (List.get_mem b j')) (Subtype.ext e')).elim

#print axioms consecutive_cut_placement
#print axioms extend_finite_cut
end UltimateL.Intro.RankMarker.SteelCaseTwo
