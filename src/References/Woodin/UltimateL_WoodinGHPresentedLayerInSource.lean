import UltimateL_WoodinGHSeedActualCore
import UltimateL_WoodinGHNativeStarPairs

/-! Re-embed a presented, fully named carrier as a genuinely protected
block of a larger native source. The canonical real anchors are unchanged
and the names of all other protected values are moved into a spare tag. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhProtectedRoute / ghProtectedRoute_m (w R f g t a p) in M :=
  ⟪GhCodePair(w,f,g,p,t,a) ∨ (GhEqual(a,p) ∧ ∃ x ∈ R, GhCodePair(w,f,g,x,f,a))⟫

structure GhLayerProtection (w R θ f g U V E D : M.Domain) : Prop where
  presented : GhPresented Z w R θ D
  included : M.MemberSubset D E
  valueIncluded : M.MemberSubset U V
  source : ∃ Q F, Wc_map_d R Q V F ∧
    (∀ a b, Rd_entry_d a b Q ↔ M.mem a R ∧ M.mem b R ∧
      ∃ c, GhCodePair w f g a b c ∧ M.mem c E) ∧
    (∀ a b x y, Rd_entry_d a x F → Rd_entry_d b y F → (Rd_entry_d a b Q ↔ M.mem x y))
  protectedBlock : ∃ L P F, Wc_map_d R P V F ∧ M.MemberSubset L R ∧
    (∀ a x, Rd_entry_d a x F → (M.mem a L ↔ M.mem x U)) ∧
    (∀ a b, Rd_entry_d a b P ↔ M.mem a R ∧ M.mem b R ∧
      ∃ c, GhCodePair w f g a b c ∧ M.mem c E) ∧
    (∀ a b x y, Rd_entry_d a x F → Rd_entry_d b y F → (Rd_entry_d a b P ↔ M.mem x y)) ∧
    (∀ a b, M.mem a R → M.mem b L → Rd_entry_d a b P → M.mem a L) ∧
    (∀ a b, M.mem a L → M.mem b L → Rd_entry_d a b P →
      ∃ c, GhCodePair w f g a b c ∧ M.mem c D) ∧
    GhLiteralAnchors (M := M) w R f g F
  slices : ∀ Y, M.MemberSubset D Y → M.MemberSubset Y E → ∃ Q W H, Wc_map_d R Q W H ∧
    (∀ a b, Rd_entry_d a b Q ↔ M.mem a R ∧ M.mem b R ∧
      ∃ c, GhCodePair w f g a b c ∧ M.mem c Y) ∧
    M.MemberSubset U W ∧ GhLiteralAnchors (M := M) w R f g H

set_option maxHeartbeats 2700000 in
theorem gh_protect_presented_layer_in_source {w R θ f g U V G d : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (idx : Kc_index_d J w f g) (th : Theta J R θ)
    (native : GhNativeCarrier Z w R θ f g U)
    (trV : M.TransitiveSet V) (uv : M.MemberSubset U V) (dv : M.mem d V) (du : ¬ M.mem d U)
    (gf : M.IsSetFunctionFromTo J G R V) (go : M.IsSetSurjectiveOnto J G R V) :
    ∃ E D, GhLayerProtection Z w R θ f g U V E D := by
  obtain ⟨B,P,H,bp,wen,bread,bedge,lit⟩ := native
  have rf a (ar : M.mem a R) := fn0_of_function_l K ((real.2 a).mp ar)
  have fr a (af : Fn0_d w w a) := (real.2 a).mpr (fn0_function_l K af)
  obtain ⟨i,d₀,k₀,h₀,iw,hw,itf,itg,dk,dn,kn⟩ := gh_index_third_digit Z real.1 idx
  obtain ⟨t,tf,it,tnf⟩ := gh_auxiliary_low_tag Z real.1 idx.fst iw itf
  obtain ⟨s,sf₀,sv⟩ := ZF.exists_constantFunction Z J (source := w) hw
  have sf := fn0_of_function_l K sf₀
  have ish := (sv i h₀).mpr ⟨iw,rfl⟩
  have snf : s ≠ f := fun eq => dn ((fn0_function_l K idx.fst).1.2 i d₀ h₀ itf (eq ▸ ish))
  have snt : s ≠ t := fun eq => dn ((fn0_function_l K tf).1.2 i d₀ h₀ it (eq ▸ ish))
  obtainₛ L,ld := ⟪a ∈ R | ∃ p ∈ R, GhProtectedRoute(w,R,f,g,t,a,p)⟫
  have lr : M.MemberSubset L R := fun a al => ((ld a).mp al).1
  have unique a p q (pr : M.mem p R) (qr : M.mem q R)
      (ap : GhProtectedRoute (M := M) w R f g t a p) (aq : GhProtectedRoute (M := M) w R f g t a q) :
      p = q := by
    rcases ap with pa|⟨rfl,x,xr,xa⟩
    · rcases aq with qa|⟨_,y,yr,ya⟩
      · exact (gh_codePair_inj Z idx (rf _ pr) tf (rf _ qr) tf pa qa).1
      · exact (tnf (gh_codePair_inj Z idx (rf _ pr) tf (rf _ yr) idx.fst pa ya).2).elim
    · rcases aq with qa|⟨rfl,_,_,_⟩
      · exact (tnf (gh_codePair_inj Z idx (rf _ qr) tf (rf _ xr) idx.fst qa xa).2).elim
      · rfl
  obtainₛ (point) H',hf,hr := ⟪a ∈ L ↦ x ∈ U |
    ∃ p ∈ R, GhProtectedRoute(w,R,f,g,t,a,p) ∧ rd_entry0_sat_l(p,x,H)⟫ using J
  case value =>
    intro a al
    obtain ⟨_,p,pr,pa⟩ := (ld a).mp al
    obtain ⟨x,xu,px⟩ := wen.function.2.1 p pr
    refine ⟨x,xu,⟨p,pr,pa,px⟩,?_⟩
    rintro y ⟨q,qr,qa,qy⟩
    obtain rfl := unique a p q pr qr pa qa
    exact (fn0_function_l K wen.function).1.2 _ _ _ px qy
  have up {a p x} (ar : M.mem a R) (pr : M.mem p R)
      (pa : GhProtectedRoute (M := M) w R f g t a p) (px : Rd_entry_d p x H) : Rd_entry_d a x H' :=
    (hr a x).mpr ⟨(ld a).mpr ⟨ar,p,pr,pa⟩,p,pr,pa,px⟩
  have ho : M.IsSetSurjectiveOnto J H' L U := by
    intro x xu
    obtain ⟨p,pr,px⟩ := wen.onto x xu
    obtain ⟨a,pa⟩ := gh_codePair_exists Z real.1 idx (rf p pr) tf
    have ar := fr a pa.1
    exact ⟨a,(ld a).mpr ⟨ar,p,pr,.inl pa⟩,up ar pr (.inl pa) px⟩
  have free {p a} (pr : M.mem p R) (pa : GhCodePair w f g p s a) : ¬ M.mem a L := by
    intro al
    obtain ⟨_,q,qr,h⟩ := (ld a).mp al
    rcases h with qa|⟨_,b,br,ba⟩
    · exact snt (gh_codePair_inj Z idx (rf p pr) sf (rf q qr) tf pa qa).2
    · exact snf (gh_codePair_inj Z idx (rf p pr) sf (rf b br) idx.fst pa ba).2
  obtain ⟨F,ff,fo,keep,exactL⟩ := gh_dispatch_exclusive_map Z real idx lr sf free uv dv du hf ho gf go
  obtain ⟨E,Q,_,_,rd,re,source⟩ := gh_forward_code Z real idx trV ff fo
  have lit' : GhLiteralAnchors (M := M) w R f g F := by
    intro x a xr pair
    have ar := fr a pair.1
    exact keep _ _ (up ar ar (.inr ⟨rfl,x,xr,pair⟩) (lit x a xr pair))
  have oldPC : GhBinaryTest Z w R θ (fun a b => Rd_entry_d a b P) :=
    @gh_presented_edges_pc _ Z w R θ f g B real ad dc th _ bp bread
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  have top := gh_pc_unconditional_top Z real ad dc th
  have rout : GhBinaryTest Z w R θ (GhProtectedRoute (M := M) w R f g t) := by
    intro A B na nb
    have ft : GhPointclass Z w R θ (fun x => ∃ u, M.mem u R ∧ GhCodePair w f g u f (A x)) :=
      gh_pc_ex Z real ad dc th co (body := fun x u => GhCodePair w f g u f (A x))
        (gh_pc_name_tag Z real ad dc th co top co.2.1 (gh_real_comp Z real na co.1) f g f (fr f idx.fst))
    exact gh_pc_or Z real ad dc th (gh_pc_name_tag Z real ad dc th co top nb na f g t (fr t tf))
      (gh_pc_and Z real ad dc th (gh_pc_eq Z real ad dc th top na nb) ft)
  let rel a b := ∃ p, M.mem p R ∧ ∃ q, M.mem q R ∧
    GhProtectedRoute (M := M) w R f g t a p ∧ GhProtectedRoute (M := M) w R f g t b q ∧ Rd_entry_d p q P
  have pc : GhBinaryTest Z w R θ rel := by
    intro A B na nb
    let focus x p q := GhProtectedRoute (M := M) w R f g t (A x) p ∧
      GhProtectedRoute (M := M) w R f g t (B x) q ∧ Rd_entry_d p q P
    refine gh_pc_ex Z real ad dc th co (body := fun x p => ∃ q, M.mem q R ∧ focus x p q) ?_
    refine gh_pc_ex Z real ad dc th co (body := fun x q => focus (l x) (r x) q) ?_
    have rl := gh_real_comp Z real co.2.1 co.1
    have ll := gh_real_comp Z real co.1 co.1
    exact gh_pc_and Z real ad dc th (rout (gh_real_comp Z real na ll) rl)
      (gh_pc_and Z real ad dc th (rout (gh_real_comp Z real nb ll) co.2.1) (oldPC rl co.2.1))
  obtain ⟨D,dp,dcodes⟩ := gh_pc_paired_image Z real ad dc th co top (Q := rel) @pc f g
  have dr c (cd : M.mem c D) : M.mem c R := by
    obtain ⟨_,_,_,_,_,_,spec⟩ := dp
    exact ((spec c).mp cd).1
  have on a b (al : M.mem a L) (bl : M.mem b L) : rel a b ↔ Rd_entry_d a b Q := by
    obtain ⟨x,_,ax⟩ := hf.2.2 a al
    obtain ⟨y,_,by'⟩ := hf.2.2 b bl
    obtain ⟨_,p,pr,ap,px⟩ := (hr a x).mp ax
    obtain ⟨_,q,qr,bq,qy⟩ := (hr b y).mp by'
    have compare := (bedge p q x y px qy).trans (re a b x y (keep a x ax) (keep b y by')).symm
    constructor
    · rintro ⟨p',pr',q',qr',ap',bq',pq⟩
      obtain rfl := unique a p p' pr pr' ap ap'
      obtain rfl := unique b q q' qr qr' bq bq'
      exact compare.mp pq
    · intro ab
      exact ⟨p,pr,q,qr,ap,bq,compare.mpr ab⟩
  have protectedEq a b (ar : M.mem a R) (br : M.mem b R) (r : rel a b) :
      M.mem a L ∧ M.mem b L := by
    obtain ⟨p,pr,q,qr,ap,bq,_⟩ := r
    exact ⟨(ld a).mpr ⟨ar,p,pr,ap⟩,(ld b).mpr ⟨br,q,qr,bq⟩⟩
  have de : M.MemberSubset D E := by
    intro c cd
    obtain ⟨a,ar,b,br,pair,ab⟩ := (dcodes c (rf c (dr c cd))).mp cd
    have ⟨al,bl⟩ := protectedEq a b ar br ab
    exact (gh_native_pair_truth Z real idx ar br pair rd).mp ((on a b al bl).mp ab)
  have lc a b (ar : M.mem a R) (bl : M.mem b L) (ab : Rd_entry_d a b Q) : M.mem a L := by
    obtain ⟨x,_,ax⟩ := ff.2.2 a ar
    obtain ⟨y,yu,by'⟩ := hf.2.2 b bl
    exact (exactL a x ax).mpr (wen.transitive y yu x ((re a b x y ax (keep b y by')).mp ab))
  have retained a b (al : M.mem a L) (bl : M.mem b L) (ab : Rd_entry_d a b Q) :
      ∃ c, GhCodePair w f g a b c ∧ M.mem c D := by
    obtain ⟨ar,br,c,pair,_⟩ := (rd a b).mp ab
    exact ⟨c,pair,(dcodes c pair.1).mpr ⟨a,ar,b,br,pair,(on a b al bl).mpr ab⟩⟩
  refine ⟨E,D,dp,de,uv,⟨Q,F,source,rd,re⟩,
    ⟨L,Q,F,source,lr,exactL,rd,re,lc,retained,lit'⟩,?_⟩
  intro Y dy ye
  obtain ⟨Q',W,H'',wc,rd',same⟩ := gh_collapse_of_mono_slice Z source rd lr lc retained dy ye
  refine ⟨Q',W,H'',wc,rd',?_,?_⟩
  · intro x xu
    obtain ⟨a,al,ax⟩ := ho x xu
    exact (wc.function.bound_l ((same a x al).mp (keep a x ax))).2
  · intro x a xr pair
    have ax := lit' x a xr pair
    have xu := (wen.function.bound_l (lit x a xr pair)).2
    exact (same a x ((exactL a x ax).mpr xu)).mp ax

#print axioms gh_protect_presented_layer_in_source
end UltimateL.Intro.RankMarker
