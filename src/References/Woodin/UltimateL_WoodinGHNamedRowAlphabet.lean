import UltimateL_WoodinGHSelectionDerivation
import UltimateL_WoodinCodedCut
import UltimateL_WoodinGHKunenWords
import UltimateL_WoodinGHRealProbe
import UltimateL_WoodinHODMeasureCoherence
import UltimateL_WoodinGHPositiveDescent
import UltimateL_WoodinGHSecondRowNames

/-! A genuine single nonempty-length row inside an internally real-covered
transitive carrier forces the alphabet of the original presentation below Θ.
The carrier does not have to contain the original alphabet as an element,
or the entire presentation. This does not claim that arbitrary presentations
or their rows possess such a code. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/-- With one real-covered transitive carrier containing the genuine row, a
single coordinate recovers every letter using the constant words. -/
theorem gh_alphabet_below_of_named_row {R θ p n d X U T G : M.Domain}
    (th : Theta J R θ) (op : M.IsOrdinal p)
    (dn : M.mem d n) (words : Rq_words_d (M := M) n p X)
    (full : M.mem X U) (tr : M.TransitiveSet T) (ut : M.mem U T)
    (fn : M.IsSetFunctionFromTo J G R T) (onto : M.IsSetSurjectiveOnto J G R T) :
    M.mem p θ := by
  have pt : M.MemberSubset p T := by
    intro i ip
    obtain ⟨c,cf,ev⟩ := ZF.exists_constantFunction Z J (source := n) ip
    have cx := (words c).mpr (fn0_of_function_l K cf)
    exact (rd_entry_transitive_l tr (tr X (tr U ut X full) c cx)
      ((ev d i).mpr ⟨dn,rfl⟩)).2
  have miss := surjection_excludes_theta Z th fn onto
  rcases KP.ordinal_trichotomy_l K op th.1 with eq|lt|gt
  · exact (miss (eq ▸ pt)).elim
  · exact lt
  · exact (miss (fun x xt => pt x (op.transitive θ gt x xt))).elim

/-- Recover the actual original alphabet from the *table* of a coded system,
without a separate ordinal-code hypothesis. All measure axioms and acceptance
are tested in the ambient model, not just in the smaller coded structure. -/
theorem gh_presented_of_named_table {w R θ p I F Y T G : M.Domain}
    (hw : M.IsOmega w) (th : Theta J R θ) (op : M.IsOrdinal p)
    (idx : Fseq_space_d J w w I) (pres : GhPresentation (M := M) w p I F)
    (accept : GhAcceptedSet (M := M) w R p F Y)
    (tr : M.TransitiveSet T) (ft : M.mem F T)
    (fn : M.IsSetFunctionFromTo J G R T) (onto : M.IsSetSurjectiveOnto J G R T) :
    GhPresented Z w R θ Y := by
  obtain ⟨d,_,dw⟩ := hw.1.1
  obtain ⟨n,suc,nw⟩ := hw.1.2 d dw
  obtain ⟨s,sf,_⟩ := ZF.exists_constantFunction Z J (source := n) dw
  obtain ⟨C,tab⟩ := pres.1
  obtain ⟨U,_,su⟩ := tab.2.1 s ((idx s).mpr ⟨n,nw,sf⟩)
  obtain ⟨X,xs,u,_⟩ := pres.2.1 s n U nw (fn0_of_function_l K sf) su
  have bound := gh_alphabet_below_of_named_row Z th op suc.predecessor_mem xs
    u.1.2.1 tr (rd_entry_transitive_l tr ft su).2 fn onto
  exact ⟨p,bound,I,F,idx,pres,accept⟩

#print axioms gh_alphabet_below_of_named_row
#print axioms gh_presented_of_named_table

/-- For a real name of a measure-large set, a single bit records whether
that set or its complement is the cylinder with digit a. -/
private set_predicate GhRowDigitRead / ghRowDigitRead_m (w R X d z G q a) in M using Z.1 :=
  ⟪∃ r ∈ R, ∃ b ∈ w, GhProbeKey(w,r,b,q) ∧ ∃ B,
    rd_entry0_sat_l(r,B,G) ∧ ∀ t ∈ X, rd_entry0_sat_l(d,a,t) ↔
    ((GhEqual(b,z) ∧ t ∈ B) ∨ (¬ GhEqual(b,z) ∧ t ∉ B))⟫

set_option maxHeartbeats 1000000 in
private theorem gh_alphabet_below_of_signed_cells {w R θ p n d X G : M.Domain}
    (real : Baire_d J w R) (th : Theta J R θ) (op : M.IsOrdinal p)
    (dn : M.mem d n) (words : Rq_words_d (M := M) n p X) (gf : M.IsSetFunction J G)
    (signed : ∀ a, M.mem a p → ∃ A B,
      (∀ t, M.mem t A ↔ M.mem t X ∧ Rd_entry_d d a t) ∧
      (∀ t, M.mem t B ↔ M.mem t X ∧ ¬ M.mem t A) ∧
      ((∃ r, M.mem r R ∧ Rd_entry_d r A G) ∨ (∃ r, M.mem r R ∧ Rd_entry_d r B G))) :
    M.mem p θ := by
  apply Classical.byContradiction
  intro no
  have into : M.MemberSubset θ p := by
    rcases KP.ordinal_trichotomy_l K th.1 op with eq|tp|pt
    · exact eq ▸ fun _ h => h
    · exact op.transitive.memberSubset tp
    · exact (no pt).elim
  obtain ⟨z,empty,zw⟩ := real.1.1.1
  obtain ⟨s,sz,sw⟩ := real.1.1.2 z zw
  have ne : s ≠ z := fun h => empty z (h ▸ sz.predecessor_mem)
  obtainₛ W,un := ⟪R ∪ θ⟫
  obtainₛ D,_rel,dec := ⟪q,a ∈ W | q ∈ R ∧ a ∈ θ ∧ GhRowDigitRead(w,R,X,d,z,G,q,a)⟫ using J
  apply gh_no_real_hit Z th (D := D)
  · intro a at'
    obtain ⟨A,B,cell,neg,yes|nope⟩ := signed a (into a at')
    · obtain ⟨r,rr,rA⟩ := yes
      obtain ⟨q,qr,tag⟩ := gh_probe_key Z real rr zw
      refine ⟨q,qr,(dec q a).mpr ⟨(un q).mpr (.inl qr),(un a).mpr (.inr at'),qr,at',
        r,rr,z,zw,tag,A,rA,?_⟩⟩
      intro t tx
      constructor
      · intro hit
        exact .inl ⟨rfl,(cell t).mpr ⟨tx,hit⟩⟩
      · intro h
        rcases h with ⟨_,ta⟩|⟨nn,_⟩
        · exact ((cell t).mp ta).2
        · exact (nn rfl).elim
    · obtain ⟨r,rr,rB⟩ := nope
      obtain ⟨q,qr,tag⟩ := gh_probe_key Z real rr sw
      refine ⟨q,qr,(dec q a).mpr ⟨(un q).mpr (.inl qr),(un a).mpr (.inr at'),qr,at',
        r,rr,s,sw,tag,B,rB,?_⟩⟩
      intro t tx
      constructor
      · exact fun hit => .inr ⟨ne,fun tb => ((neg t).mp tb).2 ((cell t).mpr ⟨tx,hit⟩)⟩
      · intro h
        rcases h with ⟨eq,_⟩|⟨_,nb⟩
        · exact (ne eq).elim
        · exact ((cell t).mp (Classical.byContradiction fun na => nb ((neg t).mpr ⟨tx,na⟩))).2
  · intro q a b qa qb
    obtain ⟨_,_,qr,at',r,rr,j,_,key,B,rB,hB⟩ := (dec q a).mp qa
    obtain ⟨_,_,_,_,r',r'r,j',_,key',C,rC,hC⟩ := (dec q b).mp qb
    obtain ⟨rfl,rfl⟩ := gh_probe_key_decode Z real rr r'r qr key key'
    obtain rfl := gf.2 _ _ _ rB rC
    obtain ⟨t,tf,ev⟩ := ZF.exists_constantFunction Z J (source := n) (into a at')
    have tx := (words t).mpr (fn0_of_function_l K tf)
    have hit := (ev d a).mpr ⟨dn,rfl⟩
    exact tf.1.2 _ _ _ hit ((hC t tx).mpr ((hB t tx).mp hit))

/-- Covering the *members of one true ultrafilter*, not a catalog whose
entries are themselves ultrafilters, is enough. No carrier or real norm for
the alphabet has been supplied. The reverse does not require AD or DC. -/
theorem gh_alphabet_below_of_row_test_names {w R θ p n d X U : M.Domain}
    (real : Baire_d J w R) (th : Theta J R θ) (op : M.IsOrdinal p)
    (dn : M.mem d n) (words : Rq_words_d (M := M) n p X)
    (u : Maximal_d (ℳ := M) X U) (names : GhPoolCover Z R U) : M.mem p θ := by
  obtain ⟨G,gf,onto⟩ := names
  apply gh_alphabet_below_of_signed_cells Z real th op dn words gf
  intro a _
  obtainₛ A,cell := ⟪t ∈ X | rd_entry0_sat_l(d,a,t)⟫
  obtainₛ B,neg := ⟪t ∈ X | t ∉ A⟫
  obtainₛ Pow,pow := ⟪𝒫(X)⟫
  exact ⟨A,B,cell,neg,(maximal_decides_d K pow u (fun t ta => ((cell t).mp ta).1) neg).imp
    (onto A) (onto B)⟩


local_alias "H" => hod_model_l Z
local_alias "W" => ZFC.models_zf_l (hod_zfc Z)
local_alias "JH" => kp_pair_l (ZF.modelsKP W)

include Z in
/-- Both sides of each digit cylinder genuinely belong to HOD. No measure,
definability of the table, or assumption about the size of p is involved. -/
private theorem gh_true_hod_digit_cuts {w p n d a X : M.Domain}
    (hw : M.IsOmega w) (op : M.IsOrdinal p) (nw : M.mem n w)
    (dn : M.mem d n) (ap : M.mem a p) (words : Rq_words_d (M := M) n p X) :
    ∃ A B, Hod_d A ∧ Hod_d B ∧
      (∀ t, M.mem t A ↔ M.mem t X ∧ Rd_entry_d d a t) ∧
      ∀ t, M.mem t B ↔ M.mem t X ∧ ¬ M.mem t A := by
  let W' := W
  let e : FullMap H M := ⟨Subtype.val,fun _ _ h => Subtype.ext h,fun b y =>
    ⟨fun h => ⟨⟨y,hod_transitive_l b.property h⟩,h,rfl⟩,fun ⟨_,h,eq⟩ => eq ▸ h⟩⟩
  obtain ⟨w₀,hw₀⟩ := ZF.exists_omega W'
  have eq : w = w₀.val := hw.eq_l Z.1 (image_omega_kp_l e.map e.inj e.full W' K hw₀)
  have on := (hw.isOrdinal K).mem nw
  let n₀ : H.Domain := ⟨n,hod_ordinal_l Z on⟩
  let p₀ : H.Domain := ⟨p,hod_ordinal_l Z op⟩
  let d₀ : H.Domain := ⟨d,hod_ordinal_l Z (on.mem dn)⟩
  let a₀ : H.Domain := ⟨a,hod_ordinal_l Z (op.mem ap)⟩
  have nw₀ : M.mem n w₀.val := eq ▸ nw
  obtain ⟨X₀,_,up⟩ := hod_paired_finite_words Z (p := p₀) hw₀
    (show H.mem n₀ w₀ from nw₀)
  have same : X = X₀.val := Z.1.eq_of_same_members _ _ fun t => (words t).trans (up t).symm
  subst X
  obtainₛ A,pa := ⟪t ∈ X₀ | rd_entry0_sat_l(d₀,a₀,t)⟫ using JH
  obtainₛ B,pb := ⟪t ∈ X₀ | t ∉ A⟫ using JH
  have entry := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W')) Z.1
  refine ⟨A.val,B.val,A.property,B.property,?_,?_⟩
  · intro t
    constructor
    · intro ta
      let h : H.Domain := ⟨t,hod_transitive_l A.property ta⟩
      obtain ⟨tx,da⟩ := (pa h).mp (show H.mem h A from ta)
      exact ⟨tx,(entry d₀ a₀ h).mp da⟩
    · rintro ⟨tx,da⟩
      let h : H.Domain := ⟨t,hod_transitive_l X₀.property tx⟩
      exact (pa h).mpr ⟨tx,(entry d₀ a₀ h).mpr da⟩
  · intro t
    constructor
    · intro tb
      let h : H.Domain := ⟨t,hod_transitive_l B.property tb⟩
      exact (pb h).mp (show H.mem h B from tb)
    · rintro ⟨tx,na⟩
      let h : H.Domain := ⟨t,hod_transitive_l X₀.property tx⟩
      exact (pb h).mpr ⟨tx,na⟩

/-- It actually suffices to name only the *hereditarily ordinal-definable*
members of one finite row. The decoding map is internal to M; it need not
belong to HOD, and it must name the actual sets, not just their codes in HOD. -/
theorem gh_alphabet_below_of_hod_row_test_names {w R θ p n d X U G : M.Domain}
    (real : Baire_d J w R) (th : Theta J R θ) (op : M.IsOrdinal p)
    (nw : M.mem n w) (dn : M.mem d n) (words : Rq_words_d (M := M) n p X)
    (u : Maximal_d (ℳ := M) X U) (gf : M.IsSetFunction J G)
    (names : ∀ B, Hod_d B → M.mem B U → ∃ r, M.mem r R ∧ Rd_entry_d r B G) :
    M.mem p θ := by
  apply gh_alphabet_below_of_signed_cells Z real th op dn words gf
  intro a ap
  obtain ⟨A,B,ha,hb,cell,neg⟩ := gh_true_hod_digit_cuts Z real.1 op nw dn ap words
  obtainₛ Pow,pow := ⟪𝒫(X)⟫
  exact ⟨A,B,cell,neg,(maximal_decides_d K pow u (fun t ta => ((cell t).mp ta).1) neg).imp
    (names A ha) (names B hb)⟩

/-- An exact single-row characterization: under AD, for a nonzero finite
row smallness and the existence of real names for all its large tests are
equivalent. No countable completeness of the ultrafilter is needed. -/
theorem gh_alphabet_below_iff_row_test_names {w R θ p n d X U : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (th : Theta J R θ) (op : M.IsOrdinal p)
    (nw : M.mem n w) (dn : M.mem d n) (words : Rq_words_d (M := M) n p X)
    (u : Maximal_d (ℳ := M) X U) : M.mem p θ ↔ GhPoolCover Z R U := by
  constructor
  · intro pt
    obtain ⟨_,k,f,kt,_,inj⟩ := gh_word_numbering Z real th pt nw words
    obtain ⟨G,gf,cover⟩ := gh_small_powerset Z real th ad kt ⟨f,inj⟩
    exact ⟨G,gf,fun A au => cover A (u.1.1 A au)⟩
  exact gh_alphabet_below_of_row_test_names Z real th op dn words u

/-- Use test names from only one live row of the supplied table. All other
rows, coherence and the interpreted real set stay literally unchanged. -/
theorem gh_presented_of_one_row_test_names {w R θ p I F Y s n d U : M.Domain}
    (real : Baire_d J w R) (th : Theta J R θ) (op : M.IsOrdinal p)
    (idx : Fseq_space_d J w w I) (pres : GhPresentation (M := M) w p I F)
    (accept : GhAcceptedSet (M := M) w R p F Y)
    (nw : M.mem n w) (dn : M.mem d n) (sf : Fn0_d n w s) (su : Rd_entry_d s U F)
    (names : GhPoolCover Z R U) : GhPresented Z w R θ Y := by
  obtain ⟨X,xs,u,_⟩ := pres.2.1 s n U nw sf su
  exact ⟨p,gh_alphabet_below_of_row_test_names Z real th op dn xs u names,I,F,idx,pres,accept⟩

/-- The same finite row can be used without a decoder for its non-HOD
members. The positive test and every measure in the table are kept. -/
theorem gh_presented_of_one_hod_row {w R θ p I F Y s n d U G : M.Domain}
    (real : Baire_d J w R) (th : Theta J R θ) (op : M.IsOrdinal p)
    (idx : Fseq_space_d J w w I) (pres : GhPresentation (M := M) w p I F)
    (accept : GhAcceptedSet (M := M) w R p F Y)
    (nw : M.mem n w) (dn : M.mem d n) (sf : Fn0_d n w s) (su : Rd_entry_d s U F)
    (gf : M.IsSetFunction J G)
    (names : ∀ B, Hod_d B → M.mem B U → ∃ r, M.mem r R ∧ Rd_entry_d r B G) :
    GhPresented Z w R θ Y := by
  obtain ⟨X,xs,u,_⟩ := pres.2.1 s n U nw sf su
  exact ⟨p,gh_alphabet_below_of_hod_row_test_names Z real th op nw dn xs u gf names,
    I,F,idx,pres,accept⟩


/-- A rank-cut row supplies a strict bound even when the cut height equals
Θ. It suffices that its full space of words belongs to that row. -/
theorem gh_ranked_row_alphabet {p n d X U α T : M.Domain}
    (op : M.IsOrdinal p) (dn : M.mem d n) (words : Rq_words_d (M := M) n p X)
    (full : M.mem X U) (rank : V_d J α T) (ut : M.mem U T) : M.mem p α := by
  obtain ⟨β,B,ba,rk,ub⟩ := (ZF.v_unfold_l J Z rank U).mp ut
  have xb := ub X full
  have ob := v_ordinal_l J rk
  have nb : ¬ M.mem β p := by
    intro bp
    obtain ⟨t,tf,law⟩ := ZF.exists_constantFunction Z J (source := n) bp
    have tm := (v_transitive_l J rk) X xb t ((words t).mpr (fn0_of_function_l K tf))
    have bm := (rd_entry_transitive_l (v_transitive_l J rk) tm ((law d β).mpr ⟨dn,rfl⟩)).2
    exact KP.mem_irrefl_d K β (ZF.v_ordinal_height_l Z rk ob bm)
  rcases KP.ordinal_trichotomy_l K op ob with eq|pb|bp
  · exact eq.symm ▸ ba
  · exact (v_ordinal_l J rank).transitive β ba p pb
  · exact (nb bp).elim

/-- A genuine HOD rank-cut row bounds the ambient ordinal alphabet without
inferring that its ultrafilter measures every set in the larger model. -/
theorem gh_alphabet_below_of_hod_cut_row {w p n d X U : H.Domain} {θ : M.Domain}
    (cut : RankCut W) (c : (cut.model W).Models ZFC) (hw : H.IsOmega w)
    (pc : Wd_proper_d (pairs c)) (ot : M.IsOrdinal θ) (height : GhHodBound Z w θ)
    (op : H.IsOrdinal p) (dn : H.mem d n) (words : Rq_words_d (M := H) n p X)
    (full : H.mem X U) (ut : H.mem U cut.X) : M.mem p.val θ :=
  gh_cut_below_theta Z cut c hw pc ot height p.val
    (gh_ranked_row_alphabet W op dn words full cut.rank ut)

/-- Bounding the alphabet uses only *internal* ultrafilterhood of the
second model's row. Its literal carrier, names and bounds are the coded
data; its ambient ultrafilterhood and the full test names are consequences. -/
theorem gh_alphabet_below_of_second_coded_row {N : Structure.{0}}
    (k : N.Models KP) (e : FullMap N M) {r η V f : N.Domain} {w θ p n d U κ : M.Domain}
    (real : Baire_d J w (e.map r)) (th : Theta J (e.map r) θ) (op : M.IsOrdinal p)
    (dn : M.mem d n) (row : GHCodedMeasureRow k e p n U κ η)
    (codes : GHBoundedCoding e r η V f) : M.mem p θ := by
  obtain ⟨X,words,u,_⟩ := row.ambient Z k e codes
  exact gh_alphabet_below_of_row_test_names Z real th op dn words u
    (gh_true_measure_tests_from_second_row Z k e row codes)

/-- Direct composition at the ambient trace-presentation interface. The
coded model and its measure row are genuinely second-model data; the row
must be the literal entry of the ambient table used to accept Y. -/
theorem gh_presented_of_second_coded_row {N : Structure.{0}}
    (k : N.Models KP) (e : FullMap N M) {r η V f : N.Domain} {w θ p I F Y s n d U κ : M.Domain}
    (real : Baire_d J w (e.map r)) (th : Theta J (e.map r) θ) (op : M.IsOrdinal p)
    (idx : Fseq_space_d J w w I) (pres : GhPresentation (M := M) w p I F)
    (accept : GhAcceptedSet (M := M) w (e.map r) p F Y)
    (nw : M.mem n w) (dn : M.mem d n) (sf : Fn0_d n w s) (su : Rd_entry_d s U F)
    (row : GHCodedMeasureRow k e p n U κ η) (codes : GHBoundedCoding e r η V f) :
    GhPresented Z w (e.map r) θ Y :=
  gh_presented_of_one_row_test_names Z real th op idx pres accept nw dn sf su
    (gh_true_measure_tests_from_second_row Z k e row codes)

#print axioms gh_alphabet_below_of_second_coded_row
#print axioms gh_presented_of_second_coded_row
#print axioms gh_ranked_row_alphabet
#print axioms gh_alphabet_below_of_hod_cut_row
#print axioms gh_presented_of_one_hod_row
#print axioms gh_alphabet_below_of_hod_row_test_names
#print axioms gh_presented_of_one_row_test_names
#print axioms gh_alphabet_below_of_row_test_names
#print axioms gh_alphabet_below_iff_row_test_names
end UltimateL.Intro.RankMarker
