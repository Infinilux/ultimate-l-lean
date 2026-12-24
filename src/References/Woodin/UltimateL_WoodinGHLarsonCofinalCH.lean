import UltimateL_WoodinGHLarsonCHFibreJoin
import UltimateL_WoodinGHLarsonFirstCollapseActual
import UltimateL_WoodinGHLarsonADPairActual

/-! Cofinal actual CH fibres. For each old y the two genuine generics
are obtained in the ambient AD+DC model, not assumed as parameters. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M N E : Structure.{0}}

private theorem larson_collapse_edges_image
    (Z : M.Models ZF) (V : E.Models ZF)
    (e : FullMap N M) (i : FullMap N E) (j : FullMap E M)
    (align : ∀ a, j.map (i.map a) = e.map a)
    {H : M.Domain} {F a b : E.Domain}
    (fn : E.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP V)) F a b)
    (edges : ∀ x y, Entry_d E x y F ↔ ∃ p, M.mem (e.map p) H ∧
      ∃ s t, Entry_d N s t p ∧ i.map s = x ∧ i.map t = y) :
    ∀ x y, Entry_d M x y (j.map F) ↔ ∃ p, M.mem (e.map p) H ∧
      ∃ s t, Entry_d N s t p ∧ e.map s = x ∧ e.map t = y := by
  intro x y
  constructor
  · intro h
    obtain ⟨u,v,uv,rfl,rfl⟩ := (image_entries_l j.map j.full fn.1.1 x y).mp h
    obtain ⟨p,pH,s,t,st,su,tv⟩ := (edges u v).mp uv
    exact ⟨p,pH,s,t,st,(align s).symm.trans (congrArg j.map su),
      (align t).symm.trans (congrArg j.map tv)⟩
  · rintro ⟨p,pH,s,t,st,rfl,rfl⟩
    have h := (edges (i.map s) (i.map t)).mpr ⟨p,pH,s,t,st,rfl,rfl⟩
    simpa only [align] using
      (image_entry_iff_l j.map j.inj j.full (KP.exists_pair (ZF.modelsKP V)) Z.1
        (i.map s) (i.map t) F).mp h

private theorem larson_tag_encoding_image
    (V : E.Models ZF) (Z : M.Models ZF) (j : FullMap E M)
    {Ω A tag F W : E.Domain}
    (ff : E.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP V)) F Ω A)
    (tag' : E.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP V)) tag Ω A)
    (typed : E.IsSetRelationOn (kp_pair_l (ZF.modelsKP V)) W A)
    (recover : ∀ i b, Rd_entry_d i b F ↔ ∃ a,
      Rd_entry_d i a tag ∧ Rd_entry_d a b W) :
    M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) (j.map F) (j.map Ω) (j.map A) ∧
    M.IsSetRelationOn (kp_pair_l (ZF.modelsKP Z)) (j.map W) (j.map A) ∧
    ∀ i b, Rd_entry_d i b (j.map F) ↔ ∃ a, Rd_entry_d i a (j.map tag) ∧ Rd_entry_d a b (j.map W) := by
  have re i b C := image_entry_iff_l j.map j.inj j.full (KP.exists_pair (ZF.modelsKP V)) Z.1 i b C
  refine ⟨image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair (ZF.modelsKP Z)) j.map j.inj j.full ff,
    ⟨?_,?_⟩,?_⟩
  · intro t tt
    obtain ⟨u,uu,rfl⟩ := (j.full W t).mp tt
    obtain ⟨a,b,ab⟩ := typed.1 u uu
    exact ⟨j.map a,j.map b,image_kpair_l j.map j.full ab⟩
  · intro a b ab
    obtain ⟨a',b',ab',rfl,rfl⟩ := (image_entries_l j.map j.full typed.1 a b).mp ab
    exact ⟨j.mem.mpr (typed.2 a' b' ab').1,j.mem.mpr (typed.2 a' b' ab').2⟩
  · intro i b
    constructor
    · intro ib
      obtain ⟨i',b',ib',rfl,rfl⟩ := (image_entries_l j.map j.full ff.1.1 i b).mp ib
      obtain ⟨a,ia,ab⟩ := (recover i' b').mp ib'
      exact ⟨j.map a,(re i' a tag).mp ia,(re a b' W).mp ab⟩
    · rintro ⟨a,ia,ab⟩
      obtain ⟨i',a',ia',rfl,rfl⟩ := (image_entries_l j.map j.full tag'.1.1.1 i a).mp ia
      obtain ⟨a'',b',ab',ha,rfl⟩ := (image_entries_l j.map j.full typed.1 (j.map a') b).mp ab
      have eq := j.inj ha
      exact (re i' b' F).mp ((recover i' b').mpr ⟨a',ia',eq ▸ ab'⟩)

set_option maxHeartbeats 1500000 in
/-- For every y there is an actual z with y in L[S,z] whose actual
relative model satisfies CH. Both stages use genuine filters that
exist in the ambient model, and the letter S and the old y are fixed. -/
theorem gh_larson_cofinal_actual_ch
    (Z : M.Models ZF) {w R S y A₀ μ : M.Domain}
    (real : Baire_d (kp_pair_l (ZF.modelsKP Z)) w R)
    (ad : AD_d (kp_pair_l (ZF.modelsKP Z))) (dc : Dc_d (kp_pair_l (ZF.modelsKP Z)) w)
    (mu : M.IsOrdinal μ) (sub : M.MemberSubset S μ)
    (yR : M.mem y R) (s : Seed (M:=M) S y A₀) :
    ∃ z A, M.mem z R ∧ GhSIn S z y ∧
      ∃ q : Seed (M:=M) S z A, CH_d (kp_pair_l (ZF.modelsKP (la_model_zf_l A Z q.transitive))) := by
  let K := ZF.modelsKP Z
  let Y := relativeModel Z A₀
  let e := gh_larson_relative_inclusion Z s
  have yf := fn0_of_function_l K ((real.2 y).mp yR)
  let C := gh_larson_local_model_zfc Z real.1 mu sub yf s
  let W := ZFC.models_zf_l C
  let Kw := ZF.modelsKP W
  let I := kp_pair_l Kw
  let w₀ : Y.Domain := ⟨w,la_ordinal_l A₀ (ZF.models_kpi_l Z) s.transitive (real.1.isOrdinal K)⟩
  have hw₀ : Y.IsOmega w₀ := la_omega_l A₀ Z s.transitive real.1
  obtain ⟨A,pow⟩ := ZF.exists_powerSet W w₀
  obtain ⟨Ω,first⟩ := ZF.exists_hartogsNumber W I w₀
  obtain ⟨R₀,real₀⟩ := baire_exists_l I W hw₀
  have fibre : M.MemberSubset (e.map R₀) R := by
    intro x xR
    obtain ⟨a,aR,rfl⟩ := (e.full R₀ x).mp xR
    exact (real.2 _).mpr (image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K)
      e.map e.inj e.full ((real₀.2 a).mp aR))
  obtain ⟨h,hh⟩ := gh_larson_first_tag W C pow first
  obtain ⟨D,T,prod,cols,rows⟩ := gh_larson_ground_pair_columns C hw₀ pow
    (ZF.cardinalLess_powerSet W I pow).1
  have rM : Baire_d (kp_pair_l K) (e.map w₀) R := real
  obtain ⟨B,L,H,data,g,i,j,F,f,small,align,_,ω₁,pow₁,first₁,_,ff,bije,edges,val⟩ :=
    gh_larson_first_collapse_actual C Z e rM ad dc real₀ fibre pow first
  let E := extension_l Y W B L B (fun p => M.mem (e.map p) H)
  let CE := preserves_zfc_l data.order C g
  let V := preserves_zf_l data.order W g
  let Ke := ZF.modelsKP V
  let J := kp_pair_l Ke
  have tag₁ := image_injection_l (hEN:=V.1) (hPN:=KP.exists_pair Ke) i.map i.inj i.full hh
  obtain ⟨W₁,typed,_,rec⟩ := gh_larson_tag_entire_function V tag₁ ff
  have prod₁ := image_product_l (hEN:=V.1) (hPN:=KP.exists_pair Ke) i.map i.inj i.full prod
  have cols₁ := image_function_l (hEN:=V.1) (hPN:=KP.exists_pair Ke) i.map i.inj i.full (fn0_function_l Kw cols)
  have rows₁ := gh_larson_pair_columns_image W i (fn0_function_l Kw cols) rows
  obtain ⟨a,aa⟩ := gh_larson_subsets_of_omega_into_reals W real₀ (fun b bb => (pow b).mp bb)
  have aa₁ := image_injection_l (hEN:=V.1) (hPN:=KP.exists_pair Ke) i.map i.inj i.full aa
  have size := ZF.exists_compositionInjection V J bije.1 aa₁
  have fibre₁ : M.MemberSubset (j.map (i.map R₀)) R := (align R₀).symm ▸ fibre
  have real₁ : Baire_d (kp_pair_l K) (j.map (i.map w₀)) R := (align w₀).symm ▸ rM
  have dc₁ : Dc_d (kp_pair_l K) (j.map (i.map w₀)) := (align w₀).symm ▸ dc
  obtain ⟨Q,T',P,L',H₂,O₂,g₂,_,j₂,x,small₂,_,xs,hits,read₂,fixed₂,val₂,ch₂⟩ :=
    gh_larson_ad_pair_actual_extension CE Z j real₁ ad dc₁ ω₁ first₁ pow₁
      prod₁ f bije cols₁ rows₁ size fibre₁ (W:=W₁)
  have ⟨fnM,typedM,recM⟩ := larson_tag_encoding_image V Z j ff tag₁ typed rec
  have fn : M.IsSetFunctionFromTo (kp_pair_l K) (j.map F) (e.map Ω) (e.map A) := by
    simpa only [align] using fnM
  have ty : M.IsSetRelationOn (kp_pair_l K) (j.map W₁) (e.map A) := by
    simpa only [align] using typedM
  have rc a b : Rd_entry_d a b (j.map F) ↔ ∃ c, Rd_entry_d a c (e.map h) ∧
      Rd_entry_d c b (j.map W₁) := by simpa only [align] using recM a b
  have hitsM a b : M.mem a (e.map A) → M.mem b (e.map A) →
      (Rd_entry_d a b (j.map W₁) ↔ gh_pair_col_hit_d (e.map w₀) (e.map D)
        (e.map A) (e.map T) (j₂.map x) a b) := by
    simpa only [align] using hits a b
  obtain ⟨z,A',zf,found,q,ch⟩ :=
    gh_larson_cofinal_ch_of_two_actual_extensions Z s C data g j O₂ g₂ j₂ real.1 yf small
      (fun a => ⟨i.map a,align a⟩) val fn (larson_collapse_edges_image Z V e i j align ff edges)
      hh ty rc small₂ fixed₂ val₂ ((align w₀) ▸ xs) hitsM read₂ ch₂
  exact ⟨z,A',(real.2 z).mpr (fn0_function_l K zf),found,q,ch⟩

#print axioms gh_larson_cofinal_actual_ch
end UltimateL.Intro.RankMarker
