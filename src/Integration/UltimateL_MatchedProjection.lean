import UltimateL_WeakTowerSteel

/-! # Comparing closed projections over a common real space

The common ambient model may have more reals than either extension.
All existential witnesses in a projection are bounded by the matched
space. Membership in the closed guard is transported by one real.
-/
namespace UltimateL.Sealing.Measure
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro
universe u

section Image
variable {A D : Structure.{u}} (ZA : A.Models ZF) (ZD : D.Models ZF) (e : FullMap A D)
local_alias "IA" => kp_pair_l (ZF.modelsKP ZA)
local_alias "ID" => kp_pair_l (ZF.modelsKP ZD)
variable {w R J S T W L : A.Domain}

theorem projection_image (real : Baire_d IA w R) (digits : Npair_d IA w J)
    (pr : RealProjection ZA R J T S) :
    RealProjection ZD (e.map R) (e.map J) (e.map T) (e.map S) := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := (e.full _ _).mp hz
  have xx := (real.2 _).mp hx
  rw [e.mem,pr x hx]
  constructor
  · rintro ⟨y,r,hy,hr,h⟩
    exact ⟨e.map y,e.map r,e.mem.mpr hy,e.mem.mpr hr,
      pair_real_image ZA ZD e digits xx ((real.2 _).mp hy) h⟩
  · rintro ⟨y,r,hy,hr,h⟩
    obtain ⟨y₀,hy₀,rfl⟩ := (e.full _ _).mp hy
    have yy := (real.2 _).mp hy₀
    obtain ⟨r₀,_,h₀⟩ := rp_exists_l IA ZA digits xx yy
    have eq := rp_unique_l ID ZD.1 h (pair_real_image ZA ZD e digits xx yy h₀)
    exact ⟨y₀,r₀,hy₀,e.mem.mp (eq ▸ hr),h₀⟩

theorem branch_image (e : FullMap A D) (W L x : A.Domain) :
    Branch_d W L x ↔ Branch_d (e.map W) (e.map L) (e.map x) := by
  constructor
  · intro h t tw tx
    obtain ⟨s,sw,rfl⟩ := (e.full _ _).mp tw
    exact e.mem.mpr (h _ sw ((image_subset_iff_l e.map e.inj e.full).mp tx))
  · intro h s sw sx
    exact e.mem.mp (h _ (e.mem.mpr sw) (mapped_sub e sx))

end Image

variable {M A B D : Structure.{u}} (Z : M.Models ZF)
    (ZA : A.Models ZF) (ZB : B.Models ZF) (ZD : D.Models ZF)
    (a : FullMap M A) (b : FullMap M B) (e : FullMap A D) (f : FullMap B D)
    (align : ∀ x, e.map (a.map x) = f.map (b.map x))
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "IA" => kp_pair_l (ZF.modelsKP ZA)
local_alias "IB" => kp_pair_l (ZF.modelsKP ZB)
variable {w : M.Domain} (hw : M.IsOmega w) {R : A.Domain} {R' : B.Domain}
    (real : Baire_d IA (a.map w) R) (same : e.map R = f.map R')

include ZA ZB ZD align hw real same in
theorem transfer_checked_subset {W : M.Domain} (count : M.CardinalLessOrEqual I W w)
    {L : A.Domain} (sub : A.MemberSubset L (a.map W)) :
    ∃ L', B.MemberSubset L' (b.map W) ∧ e.map L = f.map L' := by
  obtain ⟨m,inj⟩ := count
  obtain ⟨d,_,dw⟩ := hw.1.1
  obtain ⟨v,succ,vw⟩ := hw.1.2 d dw
  have ne : a.map d ≠ a.map v := fun h => KP.mem_irrefl_d (ZF.modelsKP Z) d
    ((a.inj h).symm ▸ succ.predecessor_mem)
  let ma := a.map m
  let wa := a.map w
  obtainₛ X,xmem := ⟪i ∈ wa | ∃ s ∈ L, rd_entry0_sat_l(s,i,ma)⟫
  obtain ⟨r,code⟩ := Category.char_exists ZA (a.mem.mpr dw) (a.mem.mpr vw) X
  have rr := (real.2 r).mpr (fn0_function_l (ZF.modelsKP ZA) code.1)
  obtain ⟨r',_,eq⟩ := (f.full R' (e.map r)).mp (same ▸ e.mem.mpr rr)
  let mb := b.map m
  let wb := b.map W
  let db := b.map d
  obtainₛ T,tmem := ⟪s ∈ wb | ∃ i, rd_entry0_sat_l(s,i,mb) ∧ rd_entry0_sat_l(i,db,r')⟫
  have tb : B.MemberSubset T (b.map W) := fun x hx => ((tmem x).mp hx).1
  have check s (sw : M.mem s W) : A.mem (a.map s) L ↔ B.mem (b.map s) T := by
    obtain ⟨i,iw,si⟩ := inj.1.2.2 s sw
    have chi : Rd_entry_d (b.map i) db r' ↔ A.mem (a.map i) X := by
      refine (image_entry_iff_l f.map f.inj f.full (KP.exists_pair (ZF.modelsKP ZB))
        ZD.1 (b.map i) db r').trans ?_
      unfold db
      rw [← align i,← align d,eq]
      exact (image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP ZA))
        ZD.1 _ _ _).symm.trans (code.digit ne (a.mem.mpr iw))
    constructor
    · intro h
      exact (tmem _).mpr ⟨b.mem.mpr sw,b.map i,mapped_edge b si,
        chi.mpr ((xmem _).mpr ⟨a.mem.mpr iw,_,h,mapped_edge a si⟩)⟩
    · intro h
      obtain ⟨_,k,sk,kd⟩ := (tmem _).mp h
      obtain ⟨k₀,sk₀,rfl⟩ := read_edge b (fn0_of_function_l (ZF.modelsKP Z) inj.1) sk
      obtain rfl := inj.1.1.2 s k₀ i sk₀ si
      obtain ⟨_,t,tl,ti⟩ := (xmem _).mp (chi.mp kd)
      obtain ⟨t₀,_,rfl⟩ := (a.full _ _).mp (sub _ tl)
      have ti₀ := (image_entry_iff_l a.map a.inj a.full (KP.exists_pair (ZF.modelsKP Z))
        ZA.1 t₀ _ m).mpr ti
      exact inj.2 _ _ _ ti₀ si ▸ tl
  refine ⟨T,tb,ZD.1.eq_of_same_members _ _ fun z => ?_⟩
  constructor
  · intro hz
    obtain ⟨x,hx,rfl⟩ := (e.full _ _).mp hz
    obtain ⟨s,sw,rfl⟩ := (a.full _ _).mp (sub _ hx)
    exact (f.full _ _).mpr ⟨_,(check s sw).mp hx,(align s).symm⟩
  · intro hz
    obtain ⟨y,hy,rfl⟩ := (f.full _ _).mp hz
    obtain ⟨s,sw,rfl⟩ := (b.full _ _).mp (tb _ hy)
    exact (e.full _ _).mpr ⟨_,(check s sw).mpr hy,align s⟩


include ZD align hw real same in
/-- Transport a guarded projection over the matched reals. The underlying
homogeneous relation has already been transported by its measure rows. -/
theorem transfer_closed_projection (real' : Baire_d IB (b.map w) R')
    {J : M.Domain} (digits : Npair_d I w J)
    {H S : A.Domain} {H' : B.Domain} (sub : A.MemberSubset S R)
    (pr : ClosedProjection ZA (a.map w) R (a.map J) H S)
    (hm : e.map H = f.map H') :
    ∃ T, e.map S = f.map T ∧ B.MemberSubset T R' ∧
      ClosedProjection ZB (b.map w) R' (b.map J) H' T := by
  obtain ⟨W,L,C,wa,lw,cr,keep,proj⟩ := pr
  obtain ⟨F,space⟩ := ZF.fseq_space_exists_l I Z hw w
  have fa := image_fseq_l Z ZA a.map a.inj a.full hw real.1 space
  have fb := image_fseq_l Z ZB b.map b.inj b.full hw real'.1 space
  obtain rfl := ZA.1.eq_of_same_members W (a.map F) fun x => (wa x).trans (fa x).symm
  obtainₛ idw,bj := ⟪idₛ(w)⟫ using I
  have count := ZF.countable_fseq_l I Z hw ⟨idw,bj.1⟩ space
  obtain ⟨L',lf,eq⟩ := transfer_checked_subset Z ZA ZB ZD a b e f align hw real same count lw
  let W' := b.map F
  obtainₛ C',law := ⟪x ∈ R' | Branch_d(W',L',x) ∧ x ∈ H'⟫
  have keep' x (hx : B.mem x R') := (law x).trans (and_iff_right hx)
  have compare x y (hx : A.mem x R) (hy : B.mem y R') (xy : e.map x = f.map y) :
      A.mem x C ↔ B.mem y C' := by
    refine (keep _ hx).trans (Iff.trans ?_ (keep' _ hy).symm)
    unfold W'
    rw [branch_image e,branch_image f,← e.mem,← f.mem,align F,eq,hm,xy]
  have cc : e.map C = f.map C' := by
    apply ZD.1.eq_of_same_members
    intro z
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := (e.full _ _).mp h
      obtain ⟨y,hy,eqy⟩ := (f.full R' _).mp (same ▸ e.mem.mpr (cr x hx))
      exact (f.full _ _).mpr ⟨y,(compare x y (cr _ hx) hy eqy.symm).mp hx,eqy⟩
    · intro h
      obtain ⟨y,hy,rfl⟩ := (f.full _ _).mp h
      have yr := ((law y).mp hy).1
      obtain ⟨x,hx,eqx⟩ := (e.full R _).mp (same.symm ▸ f.mem.mpr yr)
      exact (e.full _ _).mpr ⟨x,(compare x y hx yr eqx).mpr hy,eqx⟩
  have image := projection_image ZA ZD e real (mapped_digits Z ZA a digits) proj
  rw [same,align J,cc] at image
  have ss : D.MemberSubset (e.map S) (f.map R') := same ▸ mapped_sub e sub
  obtain ⟨T,eqT,sT,pT⟩ := pull_real_projection ZB ZD f real' (mapped_digits Z ZB b digits) ss image
  exact ⟨T,eqT.symm,sT,W',L',C',fb,lf,fun x hx => ((law x).mp hx).1,keep',pT⟩

end UltimateL.Sealing.Measure
