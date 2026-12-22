import UltimateL_WoodinGHGraphTest

/-! Interpret literal real rows by one HC formula. The ground
enumeration is an existential HC object and the raw name enumeration
is represented by one real, not by a set-of-reals predicate. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Relative Internal Descriptive Pmax
open UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

private set_predicate GhRowGround_d / ghRowGround_m (T H i x w f g c a) in M :=
  ⟪Formula.satisfies_isTransitive_iff(T) ∧ Fn0_d(w,T,H) ∧
    (∀ t ∈ T, ∃ k ∈ w, rd_entry0_sat_l(k,t,H)) ∧ Fn0_d(w,w,c) ∧
    i ∈ w ∧ rd_entry0_sat_l(i,x,H) ∧ GhPackedRow(w,f,g,c,i,a)⟫

private theorem gh_row_ground_delta {n} (T H i x w f g c a : Term n) :
    (ghRowGround_m T H i x w f g c a).IsDelta0 :=
  .conj (Formula.isTransitive_delta0 _)
    (.conj (fn0_delta_l ..) (.conj (.forallMem _ (.existsMem _ (rd_entry0_delta_l ..)))
    (.conj (fn0_delta_l ..) (.conj (.mem ..) (.conj (rd_entry0_delta_l ..) (ghPackedRow_delta ..))))))

/-- Free slots are a,x,ω,f,g; the bound variables T,H,i,c are HC. -/
noncomputable def gh_row_hc_t : Kh_form_m 5 :=
  .existsE (.existsE (.existsE (.existsE (.conj
    (Kh_form_m.of_formula_l
      (ghRowGround_m (.bound 3) (.bound 2) (.bound 1) (.bound 5) (.bound 6) (.bound 7) (.bound 8)
        .newest (.bound 4))
      (ghRowGround_m_freeClosed _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl))
    (.conj (kh_rename_m hc_anchor_atoms_m (fun j => [6,7,8,2,0].get j))
      (kh_rename_m hc_anchor_exhaust_m (fun j => [6,7,8,2,0].get j)))))))

include Z in
private theorem gh_range_is_hc {ω H T : M.Domain} (hw : M.IsOmega ω)
    (hH : Kh_counted_d ω H) (onto : M.IsSetSurjectiveOnto J H ω T) :
    Kh_counted_d ω T := by
  obtain ⟨W,u,tr,hW,fn,inj⟩ := hH
  have sub : M.MemberSubset T W := by
    intro x xt
    obtain ⟨i,_,p,pair,ph⟩ := onto x xt
    obtain ⟨q,qp,xq⟩ := (kpair_union_l M pair x).mpr (.inr rfl)
    exact tr q (tr p (tr H hW p ph) q qp) x xq
  have uf := fn0_function_l (ZF.modelsKP Z) fn
  have ui : M.IsSetInjectionFromTo J u W ω := ⟨uf,fun a b k ka kb =>
    inj a (uf.input_mem_of_pairMember ka) b (uf.input_mem_of_pairMember kb) k
      (uf.output_mem_of_pairMember ka) ka kb⟩
  obtain ⟨U,trU,⟨v,vf,vi⟩,_,tu⟩ := countable_transitive_insert Z hw tr ⟨u,ui⟩ sub
  exact ⟨U,v,trU,tu,fn0_of_function_l (ZF.modelsKP Z) vf,fun a _ b _ k _ => vi a b k⟩

set_option maxHeartbeats 1000000 in
include Z in
theorem gh_row_hc_truth {ω R f g E P a x : M.Domain} (real : Baire_d J ω R)
    (idx : Kc_index_d J ω f g) (ar : M.mem a R) (xr : M.mem x R)
    (read : ∀ a b, Rd_entry_d a b P ↔ M.mem a R ∧ M.mem b R ∧
      ∃ c, GhCodePair ω f g a b c ∧ M.mem c E) :
    Kh_truth_d E (Kh_counted_d ω) gh_row_hc_t (fun j => [a,x,ω,f,g].get j) ↔
      GhRealRow Z ω R P a x := by
  let p := ghCountedQuery Z real idx read
  let v : Fin 5 → M.Domain := fun j => [a,x,ω,f,g].get j
  let ξ (T H i c : M.Domain) : Fin 9 → M.Domain := Fin.cases c (Fin.cases i (Fin.cases H (Fin.cases T v)))
  let ψ : Formula 1 9 :=
    ghRowGround_m (.bound 3) (.bound 2) (.bound 1) (.bound 5) (.bound 6) (.bound 7) (.bound 8)
      .newest (.bound 4)
  let cl : ψ.FreeClosed := ghRowGround_m_freeClosed _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have base (T H i c : M.Domain) (tc : p.HC T) (hh : p.HC H) (ih : p.HC i) (ch : p.HC c) :
      Kh_truth_d E (Kh_counted_d ω) (Kh_form_m.of_formula_l ψ cl) (ξ T H i c) ↔
        GhRowGround_d T H i x ω f g c a := by
    have args : ∀ j, p.HC (ξ T H i c j) :=
      Fin.cases ch (Fin.cases ih (Fin.cases hh (Fin.cases tc (Fin.cases (p.cover _ ar)
        (Fin.cases (p.cover _ xr) (Fin.cases p.wH (Fin.cases p.fH (Fin.cases p.gH (fun j => j.elim0)))))))))
    exact (kh_delta0_truth_l Z.1 E p.trans ψ cl (gh_row_ground_delta ..) _ args p.wH).trans
      (ghRowGround_sat_l Z.1 ⟨ξ T H i c,fun _ => ω⟩ (.bound 3) (.bound 2) (.bound 1)
        (.bound 5) (.bound 6) (.bound 7) (.bound 8) .newest (.bound 4))
  let s : Fin 5 → Fin 9 := fun j => [6,7,8,2,0].get j
  have same (T H i c : M.Domain) :
      ξ T H i c ∘ s = fun j => [ω,f,g,H,c].get j :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (fun j => j.elim0))))))
  have atoms (T H i c : M.Domain) (hh : p.HC H) (ch : p.HC c) :
      Kh_truth_d E (Kh_counted_d ω) (kh_rename_m hc_anchor_atoms_m s) (ξ T H i c) ↔
      ∀ i j u v a b, M.mem i ω → M.mem j ω → Rd_entry_d i u H → Rd_entry_d j v H →
        GhPackedRow ω f g c i a → GhPackedRow ω f g c j b → (Rd_entry_d a b P ↔ M.mem u v) := by
    have rr := kh_rename_truth_l (M:=M) (A:=E) (P:=Kh_counted_d ω) hc_anchor_atoms_m s (ξ T H i c)
    rw [same] at rr
    exact rr.trans (hc_anchor_atoms_read Z p hh ch)
  have exhaust (T H i c : M.Domain) (ch : p.HC c) :
      Kh_truth_d E (Kh_counted_d ω) (kh_rename_m hc_anchor_exhaust_m s) (ξ T H i c) ↔
      ∀ i a b, M.mem i ω → GhPackedRow ω f g c i a → M.mem b R → Rd_entry_d b a P →
        ∃ j d, M.mem j ω ∧ GhPackedRow ω f g c j d ∧ GhPredEq R P d b := by
    have rr := kh_rename_truth_l (M:=M) (A:=E) (P:=Kh_counted_d ω) hc_anchor_exhaust_m s (ξ T H i c)
    rw [same] at rr
    exact rr.trans (hc_anchor_exhaust_read Z p (H:=H) ch)
  change Kh_truth_d E (Kh_counted_d ω) gh_row_hc_t v ↔ _
  simp only [gh_row_hc_t,Kh_truth_d]
  constructor
  · rintro ⟨T,th,H,hh,i,ih,c,ch,raw,atH,ex⟩
    obtain ⟨tr,fn,on,cf,iw,ix,row⟩ := (base T H i c th hh ih ch).mp raw
    obtain ⟨C,cF,cRead⟩ := gh_decode_packed_chart Z real idx cf
    refine ⟨T,H,C,i,tr,hh,⟨fn0_function_l (ZF.modelsKP Z) fn,on,cF,?_,?_⟩,ix,(cRead i a).mpr ⟨iw,row⟩⟩
    · intro j k a b u v ju kv ja kb
      obtain ⟨jw,ar⟩ := (cRead j a).mp ja
      obtain ⟨kw,br⟩ := (cRead k b).mp kb
      exact (atoms T H i c hh ch).mp atH j k u v a b jw kw ju kv ar br
    · intro j a b ja br ba
      obtain ⟨jw,ar⟩ := (cRead j a).mp ja
      obtain ⟨k,d,kw,dr,de⟩ := (exhaust T H i c ch).mp ex j a b jw ar br ba
      exact ⟨k,d,(cRead k d).mpr ⟨kw,dr⟩,de⟩
  · rintro ⟨T,H,C,i,tr,hh,c,ix,ia⟩
    obtain ⟨b,br,bRead⟩ := gh_encode_packed_chart Z real idx c.names
    have bh := p.cover _ br
    have cf := fn0_of_function_l (ZF.modelsKP Z) ((real.2 b).mp br)
    have th := gh_range_is_hc Z real.1 hh c.onto
    obtain ⟨iw,row⟩ := (bRead i a).mp ia
    have ih := p.trans _ p.wH _ iw
    refine ⟨T,th,H,hh,i,ih,b,bh,(base T H i b th hh ih bh).mpr
      ⟨tr,fn0_of_function_l (ZF.modelsKP Z) c.ground,c.onto,cf,iw,ix,row⟩,?_,?_⟩
    · apply (atoms T H i b hh bh).mpr
      intro j k u v a d jw kw ju kv ar dr
      exact c.atoms j k a d u v ju kv ((bRead j a).mpr ⟨jw,ar⟩) ((bRead k d).mpr ⟨kw,dr⟩)
    · apply (exhaust T H i b bh).mpr
      intro j a d jw ra dr ad
      obtain ⟨k,b,kb,eq⟩ := c.exhaust j a d ((bRead j a).mpr ⟨jw,ra⟩) dr ad
      obtain ⟨kw,rb⟩ := (bRead k b).mp kb
      exact ⟨k,b,kw,rb,eq⟩

#print axioms gh_row_hc_truth
end UltimateL.Intro.RankMarker
