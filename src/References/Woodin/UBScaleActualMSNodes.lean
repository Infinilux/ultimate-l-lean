import UBScaleCommonWords

/-! Actual weak Martin–Solovay node and tree agreement. All finite
objects are recovered across member-full maps into a common extension.
The remaining row comparison premises are stated explicitly on the
actual RQ label bounds and strict projection steps. -/
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M N E : Structure.{u}} (Z : M.Models ZF) (W : N.Models ZF) (D : E.Models ZF)
variable (e : CheckedMap M E) (π : CheckedMap N E)
variable (h : M.Domain → N.Domain) (el : ModelElementary h)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "J" => kp_pair_l (ZF.modelsKP W)
local_alias "L" => kp_pair_l (ZF.modelsKP D)
variable {w Λ P Q T Pool enum θ charts : M.Domain}
variable (hw : M.IsOmega w) (hv : N.IsOmega (h w)) (hwE : E.IsOmega (e.map w))
variable (fixw : e.map w=π.map (h w)) (fixΛ : e.map Λ=π.map (h Λ))
variable (naturals : ∀ n, M.mem n w → e.map n=π.map (h n))
variable (ei : N.IsSetInjective J (h enum))

/-- Actual bound and cross-row step comparisons for the common ordinal
labels, not transport by h on labels. These are the precise remaining
inputs from paired quotient charts. -/
def MSRowComparisons : Prop :=
  (∀ k x i U a (a' : N.Domain), M.mem k w → M.mem a Λ →
      IndexedReady w P Q T Pool enum k x i U → e.map a=π.map a' →
      (Rq_label_bound_d charts U a ↔ Rq_label_bound_d (h charts) (h U) a')) ∧
  ∀ k x i j U V a b (a' b' : N.Domain), M.mem k w → M.mem a Λ → M.mem b Λ →
    IndexedEdge w P Q T Pool enum k x i j U V →
    e.map a=π.map a' → e.map b=π.map b' →
    (Rq_label_step_d θ charts U V a b ↔
     Rq_label_step_d (h θ) (h charts) (h U) (h V) a' b')

variable (rows : MSRowComparisons e π h (w:=w) (Λ:=Λ) (P:=P) (Q:=Q) (T:=T)
    (Pool:=Pool) (enum:=enum) (θ:=θ) (charts:=charts))

include Z hw naturals π e in
private theorem index_pull {k : M.Domain} (kw : M.mem k w)
    (n : N.Domain) (nk : N.mem n (h k)) :
    ∃ l, M.mem l k ∧ h l=n := by
  have e' := naturals k kw
  obtain ⟨l,lk,eq⟩ := (e.full k (π.map n)).mp (e'.symm ▸ π.mem.mpr nk)
  have lw := (hw.isOrdinal (ZF.modelsKP Z)).transitive k kw l lk
  exact ⟨l,lk,π.inj ((naturals l lw).symm.trans eq)⟩

include Z W D el hw hv fixΛ naturals ei rows in
theorem matching_word_checks {k s f : M.Domain} {g : N.Domain}
    (kw : M.mem k w) (kw' : N.mem (h k) (h w))
    (ff : Fn0_d k Λ f) (gf : Fn0_d (h k) (h Λ) g)
    (matchWord : e.map f=π.map g) :
    Rq_checks_d w P Q T Pool enum θ charts k s f ↔
      Rq_checks_d (h w) (h P) (h Q) (h T) (h Pool) (h enum) (h θ) (h charts) (h k) (h s) g := by
  classical
  have recover a (aΛ : M.mem a Λ) : ∃ a' : N.Domain, N.mem a' (h Λ) ∧ π.map a'=e.map a :=
    (π.full (h Λ) _).mp (fixΛ ▸ e.mem.mpr aΛ)
  let l (a : M.Domain) : N.Domain :=
    if ha : M.mem a Λ then Classical.choose (recover a ha) else Classical.choice N.nonempty
  have lEq a (aΛ : M.mem a Λ) : e.map a=π.map (l a) := by
    simp only [l,dite_eq_left aΛ]
    exact (Classical.choose_spec (recover a aΛ)).2.symm
  have row i a (ia : Rd_entry_d i a f) : Rd_entry_d (h i) (l a) g := by
    have iw := (hw.isOrdinal (ZF.modelsKP Z)).transitive k kw i (ff.bound_l ia).1
    have eqi := naturals i iw
    have eqa := lEq a (ff.bound_l ia).2
    apply (checked_rd_iff W D π (h i) (l a) g).mpr
    rw [←eqi,←eqa,←matchWord]
    exact (checked_rd_iff Z D e i a f).mp ia
  apply finite_ms_checks_transfer Z W h el ((hv.isOrdinal (ZF.modelsKP W)).mem kw') ei
    (fun n nk => index_pull Z e π h hw naturals kw n nk) ff (fn0_function_l (ZF.modelsKP W) gf).1 l row
  · intro i U a r ia
    exact rows.1 k s i U a (l a) kw (ff.bound_l ia).2 r (lEq a (ff.bound_l ia).2)
  · intro i j U V a b r ia jb
    exact rows.2 k s i j U V a b (l a) (l b) kw (ff.bound_l ia).2 (ff.bound_l jb).2 r
      (lEq a (ff.bound_l ia).2) (lEq b (ff.bound_l jb).2)

include Z W D el hw hv hwE fixw fixΛ naturals ei rows in
theorem actual_ms_node_transfer {p : M.Domain} {p' : N.Domain}
    (rel : M.IsSetRelation I p) (rel' : N.IsSetRelation J p')
    (pp : e.map p=π.map p') :
    Rq_complement_node_d w P Q T Pool enum θ charts Λ p ↔
      Rq_complement_node_d (h w) (h P) (h Q) (h T) (h Pool) (h enum) (h θ) (h charts) (h Λ) p' := by
  constructor
  · rintro ⟨k,kw,s,f,sf,ff,zip,checks⟩
    have ke := naturals k kw
    have hk : N.mem (h k) (h w) := π.mem.mp (by rw [←ke,←fixw]; exact e.mem.mpr kw)
    obtain ⟨g,gf,eg⟩ := common_finite_word Z W D e π hw hv hwE fixw fixΛ ke kw ff
    have es := digit_word_fixed Z W D e π h el hw kw naturals sf
    have sh := elementary_fn Z W h el sf
    have zipE := (rq_zip_image_l Z D e.map e.inj e.full
      (fn0_function_l (ZF.modelsKP Z) sf).1.1 (fn0_function_l (ZF.modelsKP Z) ff).1.1 rel).mp zip
    have zipN := (rq_zip_image_l W D π.map π.inj π.full
      (fn0_function_l (ZF.modelsKP W) sh).1.1 (fn0_function_l (ZF.modelsKP W) gf).1.1 rel').mpr
      (by rw [←es,←eg,←pp]; exact zipE)
    exact ⟨h k,hk,h s,g,sh,gf,zipN,
      (matching_word_checks Z W D e π h el hw hv fixΛ naturals ei rows kw hk ff gf eg).mp checks⟩
  · rintro ⟨k',kw',s',g,sf',gf,zip',checks'⟩
    obtain ⟨k,kw,eq⟩ := (e.full w (π.map k')).mp
      (fixw.symm ▸ π.mem.mpr kw')
    obtain rfl : h k=k' := π.inj ((naturals k kw).symm.trans eq)
    have ke := naturals k kw
    obtain ⟨s,sf,es⟩ := common_finite_word W Z D π e hv hw (fixw ▸ hwE)
      fixw.symm fixw.symm ke.symm kw' sf'
    obtain ⟨f,ff,eg⟩ := common_finite_word W Z D π e hv hw (fixw ▸ hwE)
      fixw.symm fixΛ.symm ke.symm kw' gf
    have hs := digit_word_fixed Z W D e π h el hw kw naturals sf
    obtain rfl : h s=s' := π.inj (hs.symm.trans es.symm)
    have sh := elementary_fn Z W h el sf
    have zipE := (rq_zip_image_l W D π.map π.inj π.full
      (fn0_function_l (ZF.modelsKP W) sh).1.1 (fn0_function_l (ZF.modelsKP W) gf).1.1 rel').mp zip'
    have zip := (rq_zip_image_l Z D e.map e.inj e.full
      (fn0_function_l (ZF.modelsKP Z) sf).1.1 (fn0_function_l (ZF.modelsKP Z) ff).1.1 rel).mpr
      (by rw [es.symm,eg.symm,pp]; exact zipE)
    exact ⟨k,kw,s,f,sf,ff,zip,
      (matching_word_checks Z W D e π h el hw hv fixΛ naturals ei rows kw kw' ff gf eg.symm).mpr checks'⟩

include Z W D el hw hv hwE fixw fixΛ naturals ei rows in
/-- Equality of the real trees themselves in a common extension, not
just equality of their old projections. The label premises are exactly
MSRowComparisons and are not claimed here to follow from UB alone. -/
theorem actual_weak_ms_tree_equal {A F S : M.Domain} {B G S' : N.Domain}
    (prod : M.IsCartesianProduct I A w Λ) (prod' : N.IsCartesianProduct J B (h w) (h Λ))
    (fs : Fseq_space_d I w A F) (gs : Fseq_space_d J (h w) B G)
    (nodes : ∀ p, M.mem p S ↔ M.mem p F ∧ Rq_complement_node_d w P Q T Pool enum θ charts Λ p)
    (nodes' : ∀ p', N.mem p' S' ↔ N.mem p' G ∧
      Rq_complement_node_d (h w) (h P) (h Q) (h T) (h Pool) (h enum) (h θ) (h charts) (h Λ) p') :
    e.map S=π.map S' := by
  have ep := image_product_l (hEN:=D.1) (hPN:=KP.exists_pair (ZF.modelsKP D))
    e.map e.inj e.full prod
  have pp := image_product_l (hEN:=D.1) (hPN:=KP.exists_pair (ZF.modelsKP D))
    π.map π.inj π.full prod'
  have ab : e.map A=π.map B := D.1.eq_of_same_members _ _ (by
    intro z; rw [ep z,pp z,fixw,fixΛ])
  have ef := image_fseq_l Z D e.map e.inj e.full hw hwE fs
  have pg := image_fseq_l W D π.map π.inj π.full hv (fixw ▸ hwE) gs
  have FG : e.map F=π.map G := D.1.eq_of_same_members _ _ (by
    intro z; rw [ef z,pg z,ab,fixw])
  have rel p (pf : M.mem p F) : M.IsSetRelation I p := by
    obtain ⟨k,_,f⟩ := (fs p).mp pf
    exact f.1.1
  have rel' p (pg : N.mem p G) : N.IsSetRelation J p := by
    obtain ⟨k,_,f⟩ := (gs p).mp pg
    exact f.1.1
  apply D.1.eq_of_same_members
  intro z
  constructor
  · intro es
    obtain ⟨p,ps,rfl⟩ := (e.full S z).mp es
    obtain ⟨pf,node⟩ := (nodes p).mp ps
    obtain ⟨p',pg,pe⟩ := (π.full G (e.map p)).mp (FG ▸ e.mem.mpr pf)
    have node' := (actual_ms_node_transfer Z W D e π h el hw hv hwE fixw fixΛ naturals ei rows
      (rel p pf) (rel' p' pg) pe.symm).mp node
    exact pe ▸ π.mem.mpr ((nodes' p').mpr ⟨pg,node'⟩)
  · intro ns
    obtain ⟨p',ps,rfl⟩ := (π.full S' z).mp ns
    obtain ⟨pg,node'⟩ := (nodes' p').mp ps
    obtain ⟨p,pf,pe⟩ := (e.full F (π.map p')).mp (FG.symm ▸ π.mem.mpr pg)
    have node := (actual_ms_node_transfer Z W D e π h el hw hv hwE fixw fixΛ naturals ei rows
      (rel p pf) (rel' p' pg) pe).mpr node'
    exact pe ▸ e.mem.mpr ((nodes p).mpr ⟨pf,node⟩)

#print axioms matching_word_checks
#print axioms actual_ms_node_transfer
#print axioms actual_weak_ms_tree_equal
end UltimateL.HODSeat.UBScaleSource
