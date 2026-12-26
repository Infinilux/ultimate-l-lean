import UltimateL_WoodinFixedSeedOldSigns
import UltimateL_SteelRecodedComplement
import UltimateL_WoodinWeakCollapseTrees

/-! Joining a signed clean birth to a probe through the same five names.
The lifted label set need not already be an ordinal: the two trees can
be recoded together, and their recoded sections remain exact on new reals. -/

namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Sealing.Measure
universe u

section Recode
variable {N : Structure.{u}} (C : N.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- A literal forcing cover on an arbitrary set alphabet gives an ordinal
alphabet with both old sections unchanged and a genuine forcing cover. -/
theorem ordinal_pair_of_wilson_probe
    (count : ∃ f : Nat → N.Domain, Function.Surjective f)
    {w A P U : N.Domain} (hw : N.IsOmega w) (ord : Cond_order_d N P U P)
    (b : Fin 5 → N.Domain) (packet : WilsonPacket Z w b)
    (signs : ∀ x, Fn0_d w w x →
      (Tp_projection_d I w w (b 1) (b 2) (b 3) x ↔ N.mem x A) ∧
      (Tp_projection_d I w w (b 1) (b 2) (b 4) x ↔ ¬ N.mem x A))
    (cover : Cr_force_cover_d (M:=N) P U w (b 1) (b 2) (b 3) (b 4)) :
    ∃ H Y F T S, N.IsOrdinal H ∧ N.IsCartesianProduct I Y w H ∧
      Fseq_space_d I w Y F ∧ Tree_d F T ∧ Tree_d F S ∧
      (∀ x, Fn0_d w w x → (Tp_projection_d I w w Y F T x ↔ N.mem x A) ∧
        (Tp_projection_d I w w Y F S x ↔ ¬ N.mem x A)) ∧
      Cr_force_cover_d (M:=N) P U w Y F T S := by
  obtain ⟨H,Y,F,ι,_,oH,prod,words,inj,_⟩ :=
    exists_common_ordinal_alphabet C (P:=b 0) hw (hw.isOrdinal (ZF.modelsKP Z))
  obtain ⟨f,enc⟩ := exists_coord_inj Z packet.1 prod inj
  obtain ⟨T,tT,nodesT,oldT⟩ := recode_tree_of_inj Z hw enc packet.2.1 words packet.2.2.1
  obtain ⟨S,tS,nodesS,oldS⟩ := recode_tree_of_inj Z hw enc packet.2.1 words packet.2.2.2
  refine ⟨H,Y,F,T,S,oH,prod,words,tT,tS,fun x fx =>
    ⟨(oldT x).trans (signs x fx).1,(oldS x).trans (signs x fx).2⟩,?_⟩
  intro p hp _
  let fields : Fin 5 → N.Domain := fun n => [w,Y,F,T,S].get n
  obtain ⟨τ,ck⟩ := Classical.axiomOfChoice (fun n => (zf_check_l N Z hp (fields n)).imp fun _ h => h.1)
  have names n := check_name_l N (check_range_l N Z) hp (ck n)
  refine ⟨τ,ck,forces_countable C ord count cr_tree_total_m cr_tree_total_m_freeClosed τ names hp ?_⟩
  intro G g gp η values
  let W := preserves_zf_l ord Z g
  obtain ⟨k,checks,full,ki⟩ := check_map_l ord Z g gp
  let em : FullMap N (extension_l N Z P U P G) := ⟨k,ki,full⟩
  have kg x := (gval_check_map_l ord Z g gp k checks x (k x)).mpr rfl
  have raw := Cr_force_cover_d.truth_l C cover ord g k kg
  have same n : η.bound n = k (fields n) := qval_unique_l (values n) (checks _ _ (ck n))
  have eq : η.bound = fun n => [k w,k Y,k F,k T,k S].get n :=
    funext (Fin.cases (same 0) (Fin.cases (same 1) (Fin.cases (same 2)
      (Fin.cases (same 3) (Fin.cases (same 4) (fun n => n.elim0))))))
  apply (cr_tree_total_sat_l W η).mpr
  change Cr_tree_total_d W η.bound
  rw [eq]
  intro x fx
  exact (raw x fx).imp
    ((recode_projection_image Z W em hw enc packet.2.1 words packet.2.2.1 nodesT x).mpr)
    ((recode_projection_image Z W em hw enc packet.2.1 words packet.2.2.2 nodesS x).mpr)

end Recode

section Birth
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w δ K P U : M.Domain} {G : M.Domain → Prop}
    (hi : Levy Z w δ K P U) (g : Generic_d M P U P G)
local_alias "E" => extension_l M Z P U P G
local_alias "CE" => preserves_zfc_l (Levy.poset Z hi) C g
local_alias "ZE" => ZFC.models_zf_l CE
local_alias "J" => kp_pair_l (ZF.modelsKP ZE)
variable (e : FullMap M E) (eg : ∀ z, Gval_d M P U P G z (e.map z))
local notation "Stage" => OrdinaryHCStage (w:=w) (δ:=δ) C e

/-- A property of the *same* two lists of names. The probe is allowed to
produce its result independently of the comparisons at the clean prefixes;
no equality between generic-extension embeddings is required here. -/
def JoinedProbe (s : Stage) (wrd : Fin 5 → s.model.Domain)
    (V : M.Domain) (B L : E.Domain) : Prop :=
  ∃ τ ρ : Fin 5 → M.Domain,
    (∀ k, Qval_d M s.P₀ s.R₀ s.P₀ (fun q => M.mem q s.P₀ ∧ G q) (τ k) (wrd k)) ∧
    (∀ t : Stage, M.MemberSubset s.α t.α → M.mem t.P₀ V → M.mem t.R₀ V →
       ReadsAllNames C e t → NamedStageWilson C e t τ ρ) ∧
    ∃ b : Fin 5 → E.Domain, (∀ k, Qval_d M P U P G (ρ k) (b k)) ∧
      Cr_force_cover_d (M:=E) B L (e.map w) (b 1) (b 2) (b 3) (b 4)

include hi g eg in
/-- The actual lifted values supplied by a probe have the right sections
on every full-collapse real. Neither the primitive seed nor its ordinal
alphabet has to be reconstructed from the computed covering predicate. -/
theorem joined_probe_signed_fields (s : Stage) (live : ReadsAllNames C e s)
    (hw : M.IsOmega w) (wd : M.mem w δ)
    (reg : M.IsRegularCardinal I δ) (sl : M.IsStrongLimitCardinal I δ)
    {V : M.Domain} (rank : V_d I δ V) (v : Fin 5 → s.model.Domain)
    {B L A : E.Domain}
    (old : ∀ x, Fn0_d (e.map w) (e.map w) x →
      (Tp_projection_d J (e.map w) (e.map w) (s.i.map (v 1)) (s.i.map (v 2)) (s.i.map (v 3)) x ↔ E.mem x A) ∧
      (Tp_projection_d J (e.map w) (e.map w) (s.i.map (v 1)) (s.i.map (v 2)) (s.i.map (v 4)) x ↔ ¬ E.mem x A))
    (p : JoinedProbe C e s v V B L) :
    ∃ b : Fin 5 → E.Domain, WilsonPacket ZE (e.map w) b ∧
      (∀ x, Fn0_d (e.map w) (e.map w) x →
        (Tp_projection_d J (e.map w) (e.map w) (b 1) (b 2) (b 3) x ↔ E.mem x A) ∧
        (Tp_projection_d J (e.map w) (e.map w) (b 1) (b 2) (b 4) x ↔ ¬ E.mem x A)) ∧
      Cr_force_cover_d (M:=E) B L (e.map w) (b 1) (b 2) (b 3) (b 4) := by
  obtain ⟨τ,ρ,original,cmp,b,probeRead,cov⟩ := p
  obtain ⟨a,b',read,_,fields,signs⟩ :=
    full_named_wilson_from_clean_prefixes C hi g e eg s hw wd reg sl rank τ ρ cmp
  have oldEq k : a k = s.i.map (v k) := qval_unique_l (read k).1 (live _ _ (original k))
  have newEq : b' = b := funext fun k => qval_unique_l (read k).2 (probeRead k)
  subst b'
  refine ⟨b,fields,?_,cov⟩
  intro x fx
  obtain ⟨pos,neg⟩ := signs x fx
  rw [oldEq 1,oldEq 2,oldEq 3] at pos
  rw [oldEq 1,oldEq 2,oldEq 4] at neg
  exact ⟨pos.symm.trans (old x fx).1,neg.symm.trans (old x fx).2⟩

/-- Hom* positivity rules out extraneous non-reals without a separate
subset-of-real-space hypothesis. -/
theorem hom_star_subset_baire {A R : E.Domain} (baire : Baire_d J (e.map w) R)
    (h : HomStarWitness (C:=C) (w:=w) (δ:=δ) (e:=e) A) : E.MemberSubset A R := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,pos,_⟩ := h
  intro x hx
  obtain ⟨t,_,_,_,y,fy,eq,_⟩ := (pos x).mp hx
  have fx : Fn0_d (e.map w) (e.map w) x := eq ▸ t.square w ▸
    image_fn0_weak_l (ZF.modelsKP (ZFC.models_zf_l t.zfc)) ZE.1 t.i.map t.i.inj t.i.full fy
  exact (baire.2 x).mpr (fn0_function_l (ZF.modelsKP ZE) fx)

include hi g eg in
/-- Cofinal *canonical collapse* probes suffice; the seed and two lists
of names may depend on the collapse size. No ordinal assumption on the
lifted labels, complement assertion for arbitrary posets, extrapolation
of old signs to new reals, or extraneous subset hypothesis is required.
The construction of the joined probes is still an input. -/
theorem mem_gamma_of_hom_star_cofinal_named_probes
    (count : ∃ f : Nat → M.Domain, Function.Surjective f)
    (hw : M.IsOmega w) (wd : M.mem w δ)
    (reg : M.IsRegularCardinal I δ) (sl : M.IsStrongLimitCardinal I δ)
    {V : M.Domain} (rank : V_d I δ V) {A R Γ : E.Domain}
    (baire : Baire_d J (e.map w) R) (top : TopGamma (M:=E) (e.map w) R Γ)
    (hom : HomStarWitness (C:=C) (w:=w) (δ:=δ) (e:=e) A)
    (run : ∀ (s : Stage) (Ω Q F : M.Domain) (TP TN R₀ X : s.model.Domain),
      M.IsOrdinal Ω → M.IsCartesianProduct I Q w Ω → Fseq_space_d I w Q F →
      M.mem s.P₀ V → M.mem s.R₀ V → ReadsAllNames C e s →
      GroundPair (ZFC.models_zf_l s.zfc) (s.j.map w) R₀ X (s.j.map Ω) (s.j.map Q) (s.j.map F) TP TN →
      WilsonCoverBelow (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l s.zfc))) (s.j.map δ) (s.j.map w)
        (s.j.map Q) (s.j.map F) TP TN →
      ∀ α, E.IsOrdinal α → ∃ κ, E.mem α κ ∧ E.IsUncountableCardinal J (e.map w) κ ∧
      ∀ B L, Fseq_space_d J (e.map w) κ B → Cond_order_d E B L B →
        (∀ p q, Entry_d E p q L ↔ E.mem p B ∧ E.mem q B ∧ E.MemberSubset q p) →
        JoinedProbe C e s (fun k => [s.j.map Ω,s.j.map Q,s.j.map F,TP,TN].get k) V B L) :
    E.mem A Γ := by
  obtain ⟨f,onto⟩ := count
  have ec := extension_countable_l (B:=P) (R:=U) (z:=P) (G:=G) Z f onto
  refine (top A).mpr ⟨hom_star_subset_baire C hi g e baire hom,?_⟩
  obtain ⟨Ω,Q,F,oΩ,prod,words,s,pV,uV,live,TP,TN,R₀,X,pair,bounded,old⟩ :=
    clean_birth_of_hom_star C hi g e eg hw wd reg sl rank hom
  apply tree_top ZE CE baire
  apply tree_ub_of_collapse_probes CE ec baire.1
  intro α oα
  obtain ⟨κ,lt,card,cert⟩ := run s Ω Q F TP TN R₀ X oΩ prod words pV uV live pair bounded α oα
  refine ⟨κ,lt,card,?_⟩
  intro B L sp ord rule
  let v : Fin 5 → s.model.Domain := fun n => [s.j.map Ω,s.j.map Q,s.j.map F,TP,TN].get n
  have loc := cert B L sp ord rule
  obtain ⟨b,packet,signs,cov⟩ := joined_probe_signed_fields C hi g e eg s live hw wd reg sl rank v
    (A:=A) (by
      intro x fx
      change (Tp_projection_d J (e.map w) (e.map w) (s.i.map (s.j.map Q)) (s.i.map (s.j.map F))
        (s.i.map TP) x ↔ E.mem x A) ∧ (Tp_projection_d J (e.map w) (e.map w) (s.i.map (s.j.map Q))
        (s.i.map (s.j.map F)) (s.i.map TN) x ↔ ¬ E.mem x A)
      simpa only [s.square] using old x fx) loc
  exact ordinal_pair_of_wilson_probe CE ec baire.1 ord b packet signs cov

#print axioms ordinal_pair_of_wilson_probe
#print axioms joined_probe_signed_fields
#print axioms hom_star_subset_baire
#print axioms mem_gamma_of_hom_star_cofinal_named_probes
end Birth
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
