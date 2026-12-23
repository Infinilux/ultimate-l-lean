import UltimateL_WoodinGHPlayChoice

/-! The image of an internally countable sample under a partial
chart injects into the internal natural numbers. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R D U V W P Q T X Y S L G A B C I F E N n m i x y a b α β κ δ q u v f g h k r s d c : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d J w)
    (ultra : Maximal_d (ℳ := M) D U) (cc : FilterZF.Cc_d w D U)
    (chart : Rq_ordinal_quotient_d Z D κ U G δ q)
    (xs : Rq_words_d n P X) (af : Fn0_d D X α) (left : Ed_push_d (M := M) D X U α V)
    (ys : Rq_words_d m P Y) (bf : Fn0_d D Y β) (right : Ed_push_d (M := M) D Y U β W)
variable {θ H t l z j o J₀ p K₀ : M.Domain}
    (nw : M.mem n w) (mw : M.mem m w) (suc : M.SuccessorOf m n)
    (idx : Fseq_space_d J w w I)
variable {M₀ J₁ J₂ T₀ U₀ σ η : M.Domain}
variable (au : M.mem A U) (sf : Fn0_d n w s) (op : M.IsOrdinal P)
variable (ne : ∃ c, M.mem c δ)
    (plenty : ∀ i W, M.mem i w → GhPoolEntry (M := M) w P i W →
      ∃ B, M.mem B U ∧ ∀ S, M.mem S B → ∃ r, M.mem r S ∧ Rd_entry_d r W L)

include Z in
theorem gh_sample_image (fg : M.IsSetFunction J L) (S : M.Domain) :
    ∃ E, ∀ V, M.mem V E ↔ ∃ r, M.mem r S ∧ Rd_entry_d r V L := by
  obtainₛ F,cut := ⟪L ↾ S⟫ using J
  have ff : M.IsSetFunction J F := ⟨cut.1,fun i a b ia ib =>
    fg.2 i a b ((cut.2 i a).mp ia).2 ((cut.2 i b).mp ib).2⟩
  obtainₛ X,read := ⟪r ∈ S | ∃ V, rd_entry0_sat_l(r,V,L)⟫
  have dom : M.IsDomainOf J X F := by
    intro r
    refine (read r).trans ⟨?_,?_⟩
    · rintro ⟨rs,V,rv⟩
      exact ⟨V,(cut.2 r V).mpr ⟨rs,rv⟩⟩
    · rintro ⟨V,rv⟩
      obtain ⟨rs,rv'⟩ := (cut.2 r V).mp rv
      exact ⟨rs,V,rv'⟩
  obtain ⟨E,ran⟩ := ZF.exists_range_of_setFunction Z J ff dom
  exact ⟨E,fun V => (ran V).trans (exists_congr fun r => cut.2 r V)⟩

include Z hw in
theorem gh_image_counted (fg : M.IsSetFunction J L)
    (small : ∃ g, Fn0_d w S g ∧ M.IsSetSurjectiveOnto J g w S)
    (image : ∀ V, M.mem V E ↔ ∃ r, M.mem r S ∧ Rd_entry_d r V L) :
    GhCountedPool (M := M) w E := by
  obtain ⟨g,gf,onto⟩ := small
  obtainₛ C,un := ⟪E ∪ w⟫
  obtainₛ F,_rel,read := ⟪V,i ∈ C | ∃ r, rd_entry0_sat_l(i,r,g) ∧ rd_entry0_sat_l(r,V,L)⟫ using J
  have total V (ve : M.mem V E) : ∃ i, M.mem i w ∧ Rd_entry_d V i F := by
    obtain ⟨r,rs,rv⟩ := (image V).mp ve
    obtain ⟨i,iw,ir⟩ := onto r rs
    exact ⟨i,iw,(read V i).mpr ⟨(un V).mpr (.inl ve),(un i).mpr (.inr iw),r,ir,rv⟩⟩
  obtain ⟨z,_,zw⟩ := hw.1.1
  obtain ⟨f,ff,pick⟩ := gh_play_choice Z (hw.isOrdinal K) ⟨z,zw⟩ E total
  refine ⟨f,ff,?_⟩
  intro V W i vi wi
  obtain ⟨_,_,r,ir,rv⟩ := (read V i).mp (pick V (ff.bound_l vi).1 i vi)
  obtain ⟨_,_,s,is',sw⟩ := (read W i).mp (pick W (ff.bound_l wi).1 i wi)
  obtain rfl := (fn0_function_l K gf).1.2 _ _ _ ir is'
  exact fg.2 r V W rv sw

include Z hw dc in
theorem gh_base_rows (all : ∀ n, M.mem n w → ∃ V, M.mem V E ∧ GhPoolEntry (M := M) w P n V) :
    ∃ N, Fn0_d w E N ∧ ∀ n V, Rd_entry_d n V N → GhPoolEntry (M := M) w P n V := by
  obtainₛ C,un := ⟪w ∪ E⟫
  obtainₛ F,_rel,read := ⟪n,V ∈ C | GhPoolEntry(w,P,n,V)⟫ using J
  have total n (nw : M.mem n w) : ∃ V, M.mem V E ∧ Rd_entry_d n V F := by
    obtain ⟨V,ve,good⟩ := all n nw
    exact ⟨V,ve,(read n V).mpr ⟨(un n).mpr (.inl nw),(un V).mpr (.inr ve),good⟩⟩
  obtain ⟨N,nf,pick⟩ := dc_uniformize_l Z hw dc total
  exact ⟨N,nf,fun n V nv => ((read n V).mp (pick n V nv)).2.2⟩

#print axioms gh_sample_image
#print axioms gh_image_counted
#print axioms gh_base_rows
end UltimateL.Intro.RankMarker
