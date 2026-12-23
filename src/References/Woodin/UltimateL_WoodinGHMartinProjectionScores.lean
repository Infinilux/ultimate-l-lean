import UltimateL_WoodinGHMartinProjectionInduction
import UltimateL_WoodinGHMartinMergeGood

/-! At every positive old code the extension has exactly the same
scores as the earlier reply. Fresh scores copy the opponent instead. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge UltimateL.Intro.Category
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R I e k l D D' Q H π σ φ τ δ : M.Domain}

private theorem keeps_old {x y n v : M.Domain} (real : Baire_d J w R)
    (data : GhMSNestedMap Z w R I e k l D D' Q H π) (xy : Rd_entry_d x y π)
    (nw : M.mem n w) (nf : Fn0_d n w v) (vd : M.mem v D) (vx : M.MemberSubset v x) :
    M.MemberSubset v y := by
  obtain ⟨xr,_,a,t,s,c,b,_,_,_,old,_,_,change,_⟩ := (data.read x y).mp xy
  have xf := (real.2 x).mp xr
  have cut := gh_martin_cut_code.mp old
  have nt : M.mem n t := by
    rcases (real.1.isOrdinal K).compare_eq_l Z.1 nw cut.tw with eq|nt|tn
    · subst n
      have eq' := ((ds_restrict_iff_l J (fn0_function_l K cut.child) xf.1).mpr cut.child_prefix).eq Z.1
        ((ds_restrict_iff_l J (fn0_function_l K nf) xf.1).mpr vx)
      exact (cut.child_missing (eq'.symm ▸ vd)).elim
    · exact nt
    · have sub := ds_prefix_mono_l J (fn0_function_l K cut.child) (fn0_function_l K nf).1
        ((ds_restrict_iff_l J (fn0_function_l K cut.child) xf.1).mpr cut.child_prefix)
        ((ds_restrict_iff_l J (fn0_function_l K nf) xf.1).mpr vx)
        (((real.1.isOrdinal K).mem nw).transitive.memberSubset tn)
      exact (cut.child_missing (data.oldClosed v t c vd cut.tw cut.child sub)).elim
  have na : M.MemberSubset n a := ((cut.successor n).mp nt).elim
    (fun h => ((real.1.isOrdinal K).mem cut.kw).transitive.memberSubset h)
    (fun eq => (Z.1.eq_of_same_members n a eq) ▸ fun _ => id)
  intro p pv
  obtain ⟨i,inn,b,_,pb⟩ := nf.1 p pv
  have ne : i≠a := fun h => KP.mem_irrefl_d K a (h ▸ na i inn)
  obtain ⟨p',pb',py⟩ := (change i b).mpr ⟨real.1.transitive K n nw i inn,.inr ⟨ne,⟨p,pb,vx p pv⟩⟩⟩
  exact J.unique pb' pb ▸ py

private theorem fresh_read {n u s V A C : M.Domain} (real : Baire_d J w R)
    (data : GhMSNestedMap Z w R I e k l D D' Q H π) (uw : M.mem u D') (fresh : ¬M.mem u D)
    (nw : M.mem n w) (uf : Fn0_d n w u) (us : M.MemberSubset u s)
    (af : M.IsSetFunctionFromTo J A R δ) (cf : M.IsSetFunctionFromTo J C R δ)
    (vf : M.IsSetFunction J V)
    (ar : ∀ x a, Rd_entry_d x a A ↔ M.mem x R ∧ GhMSValue Z w R n s e σ V x a)
    (cr : ∀ x a, Rd_entry_d x a C ↔ M.mem x R ∧ GhMSValue Z w R n s e τ V x a)
    (copy : ∀ q a b, M.mem q R → (¬∃ p, Rd_entry_d p q π) → M.mem a R → M.mem b R →
      GhMSEval (M:=M) w e σ q a → GhMSEval (M:=M) w e τ q b → a=b) : A=C := by
  apply af.1.1.eq_of_pairMember_iff Z.1 cf.1.1
  intro x a
  by_cases xr : M.mem x R
  · obtain ⟨α,_,xα⟩ := af.2.2 x xr
    obtain ⟨β,_,xβ⟩ := cf.2.2 x xr
    obtain ⟨_,p,pr,v,vr,ps,pv,vα⟩ := (ar _ _).mp xα
    obtain ⟨_,q,qr,b,br,qs,qb,bβ⟩ := (cr _ _).mp xβ
    obtain rfl := gh_martin_paste_unique Z (fn0_of_function_l K ((real.2 p).mp pr))
      (fn0_of_function_l K ((real.2 q).mp qr)) ps qs
    have up : M.MemberSubset u p := by
      intro r ru
      obtain ⟨i,inn,c,_,rc⟩ := uf.1 r ru
      obtain ⟨r',rc',rp⟩ := (ps i (real.1.transitive K n nw i inn) c).mpr (.inl ⟨inn,⟨r,rc,us r ru⟩⟩)
      exact J.unique rc' rc ▸ rp
    have out := fun h => (data.cylinder_iff p pr).mp h ⟨u,uw,fresh,up⟩
    obtain rfl := copy p v b pr out vr br pv qb
    obtain rfl := vf.2 _ _ _ vα bβ
    exact ⟨fun p => af.1.2 _ _ _ xα p ▸ xβ,fun p => cf.1.2 _ _ _ xβ p ▸ xα⟩
  · exact iff_of_false (fun h => xr (af.input_mem_of_pairMember h)) (fun h => xr (cf.input_mem_of_pairMember h))

set_option maxHeartbeats 3000000 in
theorem gh_martin_nested_good_scores {z E P W J₀ Y N G L B U X K₀ η F Scores g h b : M.Domain}
    (real : Baire_d J w R) (fs : Fseq_space_d J w w I) (enum : M.IsSetBijectionFromTo J e I w)
    (dc : Dc_d J w) (zero : ∀ a, ¬M.mem a z)
    (data : GhMSNestedMap Z w R I e k l D D' Q H π) (kw : M.mem k w) (lw : M.mem l w) (kl : M.MemberSubset k l)
    (source : GhMSOriginalSource Z w E P W δ J₀ Y N G L)
    (chart : GhMSCommonPayoffChart Z w R e B N δ U X K₀) (σB : M.mem σ B) (φB : M.mem φ B)
    (sf : Fn0_d w w σ) (pf : Fn0_d w w φ)
    (ord : M.IsOrdinal η) (rank : M.IsSetFunctionFromTo J F X η)
    (rule : ∀ p q a b, Rd_entry_d p a F → Rd_entry_d q b F → (GhMSCompare Z w R p q ↔ a=b ∨ M.mem a b))
    (gf : Fn0_d w η g) (hf : Fn0_d w η h) (bf : Fn0_d w η b)
    (scores : ∀ α f i a, Rd_entry_d α f Scores →
      (Rd_entry_d i a f ↔ M.mem i w ∧ GhMSCommonCoordinate Z w R I e N X F α i a))
    (σg : Rd_entry_d σ g Scores) (φh : Rd_entry_d φ h Scores) (τb : Rd_entry_d τ b Scores)
    (win : GhMSVectorLE (M:=M) k g h)
    (embed : ∀ p q a b, Rd_entry_d p q π → M.mem a R → M.mem b R →
      GhMSEval (M:=M) w e φ p a → GhMSEval (M:=M) w e τ q b → a=b)
    (copy : ∀ q a b, M.mem q R → (¬∃ p, Rd_entry_d p q π) → M.mem a R → M.mem b R →
      GhMSEval (M:=M) w e σ q a → GhMSEval (M:=M) w e τ q b → a=b) :
    GhMartinAgree (M:=M) k h b ∧ GhMSVectorLE (M:=M) l g b := by
  have norm d V (dV : Rd_entry_d d V N) := ((source.space V).mp (source.table.output_mem_of_pairMember dV)).1
  have un d v v' (a : Rd_entry_d d v N) (b : Rd_entry_d d v' N) := source.table.1.2 _ _ _ a b
  have lr := gh_ms_common_scores_embed Z real enum ord rank norm un scores rule data.inj.1
    (fun _ iw p q p' q' pq p'q' near => gh_martin_nested_lipschitz Z real.1 data.table data.rows iw
      (fn0_of_function_l K ((real.2 p).mp (data.inj.1.input_mem_of_pairMember pq)))
      (fn0_of_function_l K ((real.2 p').mp (data.inj.1.input_mem_of_pairMember p'q'))) near
      ((data.read p q).mp pq).2.2 ((data.read p' q').mp p'q').2.2)
    (fun i u ik ui p q pq up => by
      have ud := (data.old u).mpr ⟨enum.1.1.input_mem_of_pairMember ui,i,ik,ui⟩
      obtain ⟨n,nw,uf⟩ := data.oldWords u ud
      exact keeps_old Z real data pq nw uf ud up) embed φh τb
  have equal (i a c) (ik : M.mem i k) (ia : Rd_entry_d i a h) (ic : Rd_entry_d i c b) : a=c := by
    obtain ⟨u,uI,d,dw,s,sr,V,A,ax,ui,uf,us,dv,ar,ac⟩ := ((scores τ b i c τb).mp ic).2
    have cut := (ds_restrict_iff_l J (fn0_function_l K uf) ((real.2 s).mp sr).1).mpr us
    obtain ⟨C,ca,cr⟩ := gh_ms_common_score_align Z real enum un ((scores φ h i a φh).mp ia).2 ui uf cut dv
    have ud := (data.old u).mpr ⟨uI,i,ik,ui⟩
    have cmp := gh_martin_reverse_old_profile Z real fs enum dc zero data kw kl source chart σB φB sf pf ord rank rule
      gf hf (fun i a p => ((scores σ g i a σg).mp p).2) (fun i a p => ((scores φ h i a φh).mp p).2)
      win embed copy dv (fun _ => id) ud uf sr us (chart.values _ ax) (chart.values _ (rank.input_mem_of_pairMember ca)) ar cr
    rcases (rule A C c a ac ca).mp cmp with eq|lt
    · exact eq.symm
    · exact (KP.mem_irrefl_d K c (lr i ik a c ia ic c lt)).elim
  refine ⟨?_,?_⟩
  · intro i ik c
    obtain ⟨a,_,ia⟩ := hf.2.1 i (real.1.transitive K k kw i ik)
    obtain ⟨v,_,iv⟩ := bf.2.1 i (real.1.transitive K k kw i ik)
    have eq := equal i a v ik ia iv
    exact ⟨fun ic => (fn0_function_l K hf).1.2 _ _ _ ia ic ▸ (eq.symm ▸ iv),
      fun ic => (fn0_function_l K bf).1.2 _ _ _ iv ic ▸ (eq ▸ ia)⟩
  · intro i il a c ia ic
    by_cases ik : M.mem i k
    · obtain ⟨v,_,iv⟩ := hf.2.1 i (real.1.transitive K l lw i il)
      exact (equal i v c ik iv ic) ▸ win i ik a v ia iv
    · obtain ⟨u,uI,d,dw,s,sr,V,A,ax,ui,uf,us,dv,ar,aa⟩ := ((scores σ g i a σg).mp ia).2
      have cut := (ds_restrict_iff_l J (fn0_function_l K uf) ((real.2 s).mp sr).1).mpr us
      obtain ⟨C,cc,cr⟩ := gh_ms_common_score_align Z real enum un ((scores τ b i c τb).mp ic).2 ui uf cut dv
      have ud := (data.new u).mpr ⟨uI,i,il,ui⟩
      have fresh : ¬M.mem u D := by
        intro old
        obtain ⟨_,i',i'k,ui'⟩ := (data.old u).mp old
        exact ik (enum.1.1.1.2 _ _ _ ui' ui ▸ i'k)
      have eq := fresh_read Z real data ud fresh dw uf us (chart.values _ ax)
        (chart.values _ (rank.input_mem_of_pairMember cc)) (norm d V dv) ar cr copy
      exact rank.1.2 _ _ _ aa (eq.symm ▸ cc) ▸ fun _ => id

#print axioms gh_martin_nested_good_scores
end UltimateL.Intro.RankMarker
