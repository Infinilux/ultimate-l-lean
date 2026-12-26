import UltimateL_WoodinGHNormSelectedDescent

/-! An ordinal tag may move under collapse. The real main oracle only
needs *one* marked tag-lane point replaced, even when both the ordinal
name and the stage name move. Reuse its genuine original base and its
whole original Jensen certificate. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
attribute [local irreducible] ghNormExternalEval ghNormActualWindowRead
local_alias "ev" => ghNormExternalEval ghNormActualWindowRead
set_option maxHeartbeats 960000

theorem gh_norm_changed_tag_names {w R f g H T L G D U t t' : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (base : GhNormChartBase (M:=M) w R f g T L G)
    (tags : GhNormChartTags (M:=M) w R f g H L G D t) (ut : M.mem U T) (nt : M.mem t' T) :
    ∃ m m', M.mem m R ∧ M.mem m' R ∧
      (∀ u, M.mem u R → (u=m ↔ ∃ c, M.mem c H ∧ GhCodePair w f g u g c)) ∧
      ∀ H', (∀ u, M.mem u R → (M.mem u L ↔ ∃ c, M.mem c H' ∧ GhCodePair w f g u f c)) →
        (∀ u, M.mem u R → (u=m' ↔ ∃ c, M.mem c H' ∧ GhCodePair w f g u g c)) →
        GhNormChartTags (M:=M) w R f g H' L G U t' := by
  obtain ⟨_,_,_,_,m,mr,_,_,_,_,mt⟩ := tags
  obtain ⟨_,_,_,wc,_⟩ := base
  obtain ⟨a,ar,na⟩ := wc.onto t' nt
  obtain ⟨b,br,nb⟩ := wc.onto U ut
  obtain ⟨n,pr⟩ := gh_codePair_exists Z real.1 idx (fn0_of_function_l K ((real.2 a).mp ar))
    (fn0_of_function_l K ((real.2 b).mp br))
  have nr := (real.2 n).mpr (fn0_function_l K pr.1)
  have eqv (u v : M.Domain) : u=v ↔ ∀ i, M.mem i u ↔ M.mem i v :=
    ⟨fun h=>h ▸ fun _=>Iff.rfl,Z.1.eq_of_same_members u v⟩
  exact ⟨m,n,mr,nr,fun u ur=>(eqv u m).trans (mt u ur),fun H' left right=>
    ⟨a,ar,b,br,n,nr,pr,na,nb,left,fun u ur=>(eqv u n).symm.trans (right u ur)⟩⟩

theorem gh_norm_selected_no_earlier_changed_tag {b : Basis M} {R x f g H B P S β D t α U r E t' : M.Domain}
    (bs : b.Valid Z R) (dc : Dc_d J b.w) (idx : Kc_index_d J b.w f g) (xr : M.mem x R)
    (sel : GhNormCanonicalFrame Z (b:=b) R (GhNormActualRaw Z ev b.w R b.T x f g) H B P S β D t)
    (ab : M.mem α β) (stage : Ja_d S α U) (ord : M.IsOrdinal t') (rr : M.mem r R) (er : M.MemberSubset E R)
    (yes : GhFixedGoal (M:=M) x f g E R)
    (least : ∀ Y, M.MemberSubset Y R → GhFixedGoal (M:=M) x f g Y R → GhSignedReducible Z R b.T E Y)
    (read : ∀ z, M.mem z R → (M.mem z E ↔ St_d U ghNormODRealRead_m (fun i=>[z,r,t'].get i))) : False := by
  obtain ⟨T,L,G,A,F,W,fr,base,tags,st,at',ft,wt,cert,ba⟩ := gh_norm_selected_actual_chart Z sel
  have tu := gh_norm_fixed_row_tag_mem Z bs.reals dc idx xr er yes (fun z ze=>(read z (er z ze)).mp ze)
  have ut := (gh_norm_chart_earlier_stage Z base.2.1 ft cert ba ab stage).2.2.2
  obtain ⟨m,n,mr,nr,marked,retag⟩ := gh_norm_changed_tag_names Z bs.reals idx base tags ut (base.2.1 U ut t' tu)
  obtain ⟨H',hr,up,down,unchanged,replaced⟩ := gh_norm_retag_lanes Z bs.reals idx fr.1 mr nr marked
  have lane := tags.elim fun _ ⟨_,_,_,_,_,_,_,_,l,_⟩=>l
  have tag' := retag H' (fun u ur=>(lane u ur).trans (unchanged u ur).symm) replaced
  have old := sel.genuine
  have td := ja_mono_l S K₁ (old.level.1.transitive α ab) stage.2 old.level.2 t' tu
  have fr' : GhNormActualFrame Z R b.T H B P S β D t' :=
    ⟨fr.1,old.generatorSubset,old.downset,old.seed,old.level,ord,td,old.realsInLevel⟩
  have raw := gh_norm_earlier_raw_of_row Z bs.reals idx xr fr' base st at' ft wt cert ba ab stage tu hr tag'
    rr er yes least read
  have cmp := (gh_signed_iff_either_reduces Z bs.reals bs.finite fr.1).mpr (.inl up)
  have back := (gh_signed_iff_either_reduces Z bs.reals bs.finite hr).mpr (.inl down)
  obtain ⟨d,dr,rd⟩ := gh_read_cone Z bs back
  have refl := (gh_signed_iff_either_reduces Z bs.reals bs.finite old.generatorSubset (B:=B)).mpr
    (.inl (reduces_refl Z bs.reals))
  obtain ⟨p,pr,tc⟩ := old.seed
  have rs := tc.1 p tc.2.1 R ((pr R).mpr (.inr rfl))
  have ru : M.MemberSubset R U := fun z zr=>ja_seed_l S K₁ stage.2 z (tc.1 R rs z zr)
  have good : GhNormEligible Z R b.T (GhNormActualRaw Z ev b.w R b.T x f g) H' B α t' :=
    ⟨raw,P,S,U,hr,old.generatorSubset,old.downset,old.seed,stage,ord,tu,ru⟩
  exact sel.minimum_key d H' B α t' ⟨dr,rd⟩ cmp good (.inr ⟨⟨refl,refl⟩,.inl ab⟩)

#print axioms gh_norm_changed_tag_names
#print axioms gh_norm_selected_no_earlier_changed_tag
end UltimateL.Intro.RankMarker
