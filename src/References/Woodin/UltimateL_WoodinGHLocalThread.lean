import UltimateL_WoodinGHLocalCoherence

/-! A joint thread for the transformed rows gives a genuine path
of labels. Only two adjacent digits need to come from the same
assignment at a time. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {ω P Q κ F p I C L D H x W G S : M.Domain}
  (hw : M.IsOmega ω) (wk : M.mem ω κ) (reg : M.IsRegularCardinal J κ)
  (weak : GhWeakPartition Z ω κ) (ord : M.IsOrdinal P) (pk : M.mem P κ)
  (index : Fseq_space_d J ω ω I) (tab : Fn0_d I C F)
  (alpha : GhAlphabet Z ω P κ F p)
  (sources : ∀ s X, Rd_entry_d s X L ↔ M.mem s I ∧ GhSourceOf (M := M) ω P Q H κ s X)
  (maps : ∀ s f, Rd_entry_d s f D ↔ M.mem s I ∧ GhMapOf (M := M) ω P Q H κ F p s f)


variable {n s M₀ F₀ : M.Domain} (data : GhAssignments Z ω κ p I L D)
    (xf : Fn0_d ω ω x)
    (table : ∀ s V, Rd_entry_d s V F₀ ↔ M.mem s I ∧ GhClubRow (M := M) ω κ p L D s V)
    (read : ∀ n V, Rd_entry_d n V M₀ ↔ M.mem n ω ∧ PrefixMeasureRow_d ω x F₀ n V)

variable (dc : Dc_d J ω)

include hw reg data xf table read dc in
set_option maxHeartbeats 600000 in
theorem gh_image_thread {V₀ : M.Domain} (fn : Fn0_d I V₀ F₀)
    (joint : GhJointThread (M := M) ω p M₀) :
    ∃ z, Fn0_d ω p z ∧ ∀ l, M.mem l ω →
      ∃ s f a b, Fn0_d l ω s ∧ M.MemberSubset s x ∧ Rd_entry_d s f D ∧
        Rd_entry_d a b f ∧ M.MemberSubset b z := by
  let φ : BinarySchema 4 := ⟨closedₛ ghImageTest_m (.bound 2) (.bound 3) (.bound 4) (.bound 5)
    (.bound 1) .newest⟩
  let ρ : Env M 4 := ⟨fun i => [ω,x,D,M₀].get i,fun _ => ω⟩
  have sat m A : φ.denote ρ m A ↔ GhImageTest ω x D M₀ m A := by
    simp only [φ,schema_read,ghImageTest_sat_l Z.1]
    rfl
  obtain ⟨V,H,hf,h⟩ := gh_countable_collect Z hw dc φ ρ (by
    intro m mw
    obtain ⟨s,sf,sc,_⟩ := ds_prefix_l J Z hw (fn0_function_l K xf) mw
    have sx := (ds_restrict_iff_l J sf (fn0_function_l K xf).1).mp sc
    obtain ⟨W,_,sw⟩ := fn.2.1 s ((data.indices s).mpr ⟨m,mw,sf⟩)
    have mw' := (read m W).mpr ⟨mw,s,fn0_of_function_l K sf,sx,sw⟩
    obtain ⟨n,nw,X,f,Y,sn,sa,st,yw,im⟩ := ((table s W).mp sw).2
    have ff := data.values s n X f Y nw sn sa st yw
    obtainₛ A,law := ⟪b ∈ Y | ∃ a, rd_entry0_sat_l(a,b,f)⟫
    exact ⟨A,(sat m A).mpr ⟨⟨W,mw',(im A).mpr
      ⟨fun b hb => ((law b).mp hb).1,κ,oc_self_club_l reg.isLimitOrdinal,
        fun a _ _ b ab => (law b).mpr ⟨(ff.bound_l ab).2,a,ab⟩⟩⟩,
      s,f,fn0_of_function_l K sf,sx,st,fun b hb => ((law b).mp hb).2⟩⟩)
  obtain ⟨z,zf,cut⟩ := joint V H hf (fun n A na => ((sat n A).mp (h n A na)).1)
  refine ⟨z,zf,?_⟩
  intro l lw
  obtain ⟨D',_,ld⟩ := hf.2.1 l lw
  obtain ⟨b,bd,_,bz⟩ := cut l D' ld
  obtain ⟨_,s,f,sf,sx,st,hit⟩ := (sat l D').mp (h l D' ld)
  obtain ⟨a,ab⟩ := hit b bd
  exact ⟨s,f,a,b,sf,sx,st,ab,bz⟩

include hw reg tab maps data xf table read dc in
set_option maxHeartbeats 700000 in
theorem gh_local_path {V₀ : M.Domain} (fn : Fn0_d I V₀ F₀)
    (space : Fseq_space_d J ω Q H) (prod : M.IsCartesianProduct J W ω p)
    (words : Fseq_space_d J ω W G) (label : GhLabelTree (M := M) ω P κ Q H F p W G S)
    (joint : GhJointThread (M := M) ω p M₀) :
    Tp_projection_d J ω ω W G S x := by
  obtain ⟨z,zf,approx⟩ := gh_image_thread Z hw reg data xf table read dc fn joint
  obtain ⟨q,qf,zip⟩ := td_zip_exists_l Z prod xf zf
  refine (tp_zip_branch_l Z prod xf).mpr
    ⟨z,q,zf,qf,zip,(gh_label_branch Z hw words label xf zf qf zip).mpr ?_⟩
  intro n m s u U V y c suc sf sx uf ux su uv ny mc active
  obtain ⟨l,sl,lw⟩ := hw.1.2 m (zf.bound_l mc).1
  obtain ⟨t,f,a,b,tf,tx,ft,ab,bz⟩ := approx l lw
  obtain ⟨_,j,_,tj,A,R,X,h,enc⟩ := (maps t f).mp ft
  obtain rfl := Structure.IsDomainOf.eq Z.1 (fn0_function_l K tf).2.1 (fn0_function_l K tj).2.1
  obtain ⟨ax,good⟩ := (gh_encoder_read Z enc).mp ab
  have ow := hw.isOrdinal K
  have ol := ow.mem lw
  have ml := sl.predecessor_mem
  have nl := ol.transitive m ml n suc.predecessor_mem
  have tree : Tree_d H H := ⟨fun _ h => h,fun _ _ _ h _ => h⟩
  have run := gh_encoding_run Z hw reg.isCardinal.1 tab h.1 h.2.1 ((h.2.2 a).mp ax) good tf
    (ow.transitive l lw) ol space tree
  have cut := (ds_restrict_iff_l J (fn0_function_l K good.1) (fn0_function_l K zf).1).mpr bz
  have fx := (fn0_function_l K xf).1
  exact run n m s u U V y c suc sf (gh_word_cut Z sf tf fx sx tx (ol.transitive n nl))
    uf (gh_word_cut Z uf tf fx ux tx (ol.transitive m ml)) su uv
    ((cut.2 n y).mpr ⟨nl,ny⟩) ((cut.2 m c).mpr ⟨ml,mc⟩) active

#print axioms gh_image_thread
#print axioms gh_local_path
end UltimateL.Intro.RankMarker
