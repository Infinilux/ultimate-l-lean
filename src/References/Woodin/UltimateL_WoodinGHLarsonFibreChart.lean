import UltimateL_WoodinGHLarsonLiftedGeneric

/-! After constructing a local Boolean chart, lift the actual poset
and its names, rows, and point filters. The soundness of arbitrary
ambient generic filters is the stronger theorem from LiftedGeneric. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive
open UltimateL.Sealing
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap N M)
local_alias "K" => ZF.modelsKP Z
local_alias "K₀" => ZF.modelsKP W
local_alias "I" => kp_pair_l K
local_alias "J" => kp_pair_l K₀

include Z W in
theorem gh_larson_filter_full_push {P Q B Y G : N.Domain}
    (g : GhLarsonFilterOn P Q B Y G) :
    GhLarsonFilterOn (e.map P) (e.map Q) (e.map B) (e.map Y) (e.map G) := by
  obtain ⟨gp,gy,⟨p,pg⟩,up,dir,meet⟩ := g
  have sub := @image_subset_iff_l N M e.map e.inj e.full
  have entry := image_entry_iff_l e.map e.inj e.full (KP.exists_pair K₀) Z.1
  refine ⟨(sub ..).mpr gp,(sub ..).mpr gy,⟨_,e.mem.mpr pg⟩,?_,?_,?_⟩
  · intro p pg q qp qy pq
    obtain ⟨p',pg',rfl⟩ := (e.full G p).mp pg
    obtain ⟨q',qp',rfl⟩ := (e.full P q).mp qp
    exact e.mem.mpr (up p' pg' q' qp' (e.mem.mp qy) ((entry p' q' Q).mpr pq))
  · intro p pg q qg
    obtain ⟨p',pg',rfl⟩ := (e.full G p).mp pg
    obtain ⟨q',qg',rfl⟩ := (e.full G q).mp qg
    obtain ⟨r,rg,rp,rq⟩ := dir p' pg' q' qg'
    exact ⟨e.map r,e.mem.mpr rg,(entry r p' Q).mp rp,(entry r q' Q).mp rq⟩
  · intro j jy D jd
    obtain ⟨j',D',jd',rfl,rfl⟩ := @image_entry_pull_l N M K₀ Z.1 e.map e.inj e.full B _ _ jd
    obtain ⟨p,pg,pd⟩ := meet j' (e.mem.mp jy) D' jd'
    exact ⟨e.map p,e.mem.mpr pg,e.mem.mpr pd⟩

include Z W in
theorem gh_larson_value_full_push {w τ G x : N.Domain} (v : GhLarsonValueOn w τ G x) :
    GhLarsonValueOn (e.map w) (e.map τ) (e.map G) (e.map x) := by
  have entry := image_entry_iff_l e.map e.inj e.full (KP.exists_pair K₀) Z.1
  have pull := @image_entry_pull_l N M K₀ Z.1 e.map e.inj e.full
  intro i a
  constructor
  · intro ia
    obtain ⟨i',a',ia',rfl,rfl⟩ := pull ia
    obtain ⟨iw,p,pg,t,it,pt⟩ := (v i' a').mp ia'
    exact ⟨e.mem.mpr iw,_,e.mem.mpr pg,_,image_kpair_l e.map e.full it,(entry p t τ).mp pt⟩
  · rintro ⟨iw,p,pg,t,it,pt⟩
    obtain ⟨p',t',pt',rfl,rfl⟩ := pull pt
    obtain ⟨i',a',it',rfl,rfl⟩ := image_kpair_pull_l K₀ Z.1 e.map e.inj e.full it
    exact (entry i' a' x).mp ((v i' a').mpr ⟨e.mem.mp iw,p',e.mem.mp pg,t',it',pt'⟩)

variable {w X C U P Q B τ T H L F Y : N.Domain}

include Z W in
theorem gh_larson_lifted_row_dense_open
    (hw : N.IsOmega w) (fam : GhLarsonLocalFamily W w X T H L F C)
    (code : GhLarsonPartitionForcing W w X C U P Q B) :
    ∀ j D, Rd_entry_d j D (e.map B) → M.MemberSubset D (e.map P) ∧
      (∀ p, M.mem p (e.map P) → ∃ q, M.mem q D ∧ Rd_entry_d q p (e.map Q)) ∧
      ∀ p, M.mem p D → ∀ q, M.mem q (e.map P) → Rd_entry_d q p (e.map Q) → M.mem q D := by
  intro j D jd
  obtain ⟨j',D',jd',rfl,rfl⟩ := @image_entry_pull_l N M K₀ Z.1 e.map e.inj e.full B _ _ jd
  have entry := image_entry_iff_l e.map e.inj e.full (KP.exists_pair K₀) Z.1
  have row := ((code.row j' D').mp jd').2
  obtain ⟨dense,down⟩ := gh_larson_partition_forcing_rows_dense W code hw fam.parts jd'
  refine ⟨(image_subset_iff_l e.map e.inj e.full).mpr (fun p pd => ((row p).mp pd).1),?_,?_⟩
  · intro p pp
    obtain ⟨p',pp',rfl⟩ := (e.full P p).mp pp
    obtain ⟨q,qd,qp⟩ := dense p' pp'
    exact ⟨e.map q,e.mem.mpr qd,(entry q p' Q).mp qp⟩
  · intro p pd q qp oq
    obtain ⟨p',pd',rfl⟩ := (e.full D' p).mp pd
    obtain ⟨q',qp',rfl⟩ := (e.full P q).mp qp
    exact e.mem.mpr (down p' pd' q' qp' ((entry q' p' Q).mpr oq))

include Z W in
theorem gh_larson_lifted_digit_rows
    (fam : GhLarsonLocalFamily W w X T H L F C)
    (code : GhLarsonPartitionForcing W w X C U P Q B)
    (name : ∀ p i a, GhLarsonNamePair τ p i a ↔ GhLarsonDecidesDigit P w p i a) :
    ∀ i, M.mem i (e.map w) → ∃ j D, Rd_entry_d j D (e.map B) ∧
      ∀ p, M.mem p D ↔ ∃ a, GhLarsonNamePair (e.map τ) p i a := by
  intro i iw
  obtain ⟨i',iw',rfl⟩ := (e.full w i).mp iw
  obtain ⟨Parts,ps,dp⟩ := fam.digit i' iw'
  obtain ⟨D,dd⟩ := (code.rowDomain Parts).mp ps
  have entry := image_entry_iff_l e.map e.inj e.full (KP.exists_pair K₀) Z.1
  refine ⟨_,_,(entry Parts D B).mp dd,fun p => ⟨?_,?_⟩⟩
  · intro pd
    obtain ⟨p',pd',rfl⟩ := (e.full D p).mp pd
    obtain ⟨a,t,it,pt⟩ := (gh_larson_local_digit_row W code name iw' dp dd).mp pd'
    exact ⟨_,_,image_kpair_l e.map e.full it,(entry p' t τ).mp pt⟩
  · rintro ⟨a,t,it,pt⟩
    obtain ⟨p',t',pt',rfl,rfl⟩ := @image_entry_pull_l N M K₀ Z.1 e.map e.inj e.full τ _ _ pt
    obtain ⟨j,a',it',he,rfl⟩ := image_kpair_pull_l K₀ Z.1 e.map e.inj e.full it
    obtain rfl := e.inj he
    exact e.mem.mpr ((gh_larson_local_digit_row W code name iw' dp dd).mpr ⟨a',t',it',pt'⟩)

/-- The externally readable portion of a genuine local chart, before
ordinalizing its conditions and indices. Soundness includes filters
not contained in the fibre. -/
structure GhLarsonReadableChart (w X E P Q B τ Y : M.Domain) : Prop where
  row : ∀ j D, Rd_entry_d j D B → M.MemberSubset D P ∧
    (∀ p, M.mem p P → ∃ q, M.mem q D ∧ Rd_entry_d q p Q) ∧
    ∀ p, M.mem p D → ∀ q, M.mem q P → Rd_entry_d q p Q → M.mem q D
  digits : ∀ i, M.mem i w → ∃ j D, Rd_entry_d j D B ∧
    ∀ p, M.mem p D ↔ ∃ a, GhLarsonNamePair τ p i a
  name : ∀ p i a, GhLarsonNamePair τ p i a ↔ GhLarsonDecidesDigit P w p i a
  covers : ∀ x, M.mem x X → ∃ G, GhLarsonFilterOn P Q B Y G ∧ GhLarsonValueOn w τ G x
  sound : ∀ G, GhLarsonFilterOn P Q B Y G →
    ∃ y, M.mem y E ∧ Fn0_d w w y ∧ GhLarsonValueOn w τ G y

/-- Exact small source, not an assumed external evaluation bridge:
read the actual fibre built by separation and the real chart built
from its partitions. Both the well-founded input and the payoff
stay the same. -/
theorem gh_larson_readable_source_fibre {R₀ δ S r : N.Domain} {R E : M.Domain}
    (src : GhLarsonBooleanSource Z (e.map w) R E (e.map δ) (e.map S)
      (e.map T) (e.map H) (e.map L) (e.map F) (e.map r))
    (fibre : M.MemberSubset (e.map R₀) R) (real₀ : Baire_d J w R₀)
    (words : Fseq_space_d J w w S) (real : Baire_d I (e.map w) R) :
    ∃ X C U P Q B τ Y : N.Domain,
      (∀ x, M.mem x (e.map X) ↔ M.mem x (e.map R₀) ∧ M.mem x E) ∧
      GhLarsonLocalFamily W w X T H L F C ∧
      GhLarsonPartitionForcing W w X C U P Q B ∧
      GhLarsonReadableChart (e.map w) (e.map X) E (e.map P) (e.map Q) (e.map B) (e.map τ) (e.map Y) := by
  obtain ⟨X,C,U,P,Q,B,τ,Y,same,fam,code,name,sy,_,cov,_⟩ :=
    gh_larson_source_fibre_chart Z W e src fibre real₀ words
  have xs : M.MemberSubset (e.map X) R := fun x xx => fibre x ((same x).mp xx).1
  have xe : M.MemberSubset (e.map X) E := fun x xx => ((same x).mp xx).2
  refine ⟨X,C,U,P,Q,B,τ,Y,same,fam,code,
    gh_larson_lifted_row_dense_open Z W e real₀.1 fam code,
    gh_larson_lifted_digit_rows Z W e fam code name,
    gh_larson_lift_name_iff Z W e name,?_,?_⟩
  · intro x xx
    obtain ⟨x',xx',rfl⟩ := (e.full X x).mp xx
    obtain ⟨G,g,v⟩ := cov x' xx'
    exact ⟨e.map G,gh_larson_filter_full_push Z W e g,gh_larson_value_full_push Z W e v⟩
  · intro G hG
    exact gh_larson_lifted_generic_sound Z W e src real xs xe fam code name
      ((image_subset_iff_l e.map e.inj e.full).mpr sy) hG

#print axioms gh_larson_readable_source_fibre
end UltimateL.Intro.RankMarker
