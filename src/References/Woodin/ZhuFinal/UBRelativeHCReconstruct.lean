import UBRelativeFirstHartogsBound
namespace UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 5000000

/-- No reference to the original section occurs in this read rule. The
input is a real in the specified degree and above the strategy code. -/
set_predicate VpHCReadValue / vp_hc_read_value_m (w o f g R S L H c σ d a) in M using Z,J,Z.1 :=
  ⟪∃ x∈R,∃ r∈R,∃ t∈R,∃ b∈R,RelLe(S,c,x)∧RelDegree(R,S,x,d)∧
    Gm_follows_d[false] (w,σ,r)∧re_sat_l(L,r,x)∧re_sat_l(H,r,t)∧
    RelDegree(R,S,t,d)∧re_sat_l(H,t,b)∧HCDecoded(w,o,f,g,b,a)⟫

include Z in
theorem vp_hc_read_sound {w o f g R S L H T idx c σ d a s:M.Domain}
    (real:Baire_d J w R) (num:Gs_number_d J w T idx)
    (ix:Kc_index_d J w f g) (dec:Gs_decode_d J w T idx c σ)
    (sc:VpHCStrategyCode Z w o f g R S L H idx c s)
    (read:VpHCReadValue Z w o f g R S L H c σ d a) :
    Entry_d M d a s := by
  obtain ⟨σ',code,sw⟩ := sc
  obtain rfl := re_unique_l J Z.1 code (gs_decode_re Z num dec)
  obtain ⟨x,xR,r,rR,t,tR,b,bR,_,xd,follow,ex,et,td,eb,hc⟩ := read
  obtain ⟨y,yR,t',t'R,ey,et',yt,z,zR,b',b'R,d',v,_,eb',t'd',dv,code'⟩ :=
    sw r rR follow
  have te := re_unique_l J Z.1 et' et
  subst t'
  obtain rfl := (relative_degree_eq Z tR tR t'd' td).mpr ⟨rel_le_refl Z S t,rel_le_refl Z S t⟩
  have be := re_unique_l J Z.1 eb' eb
  subst b'
  obtain rfl := hc_decode_unique Z real.1 ix (fn0_of_function_l K ((real.2 b).mp bR)) code' hc
  exact dv

include Z in
theorem vp_hc_read_complete {w o f g R S L H T idx c σ d s x:M.Domain}
    (real:Baire_d J w R) (words:Fseq_space_d J w w T) (num:Gs_number_d J w T idx)
    (clock:Turns Z w L H)
    (uniform:∀ y A (seed:Seed (M:=M) S y A),
      let W:=la_model_zf_l A Z seed.transitive
      ∃ v l h:(relativeModel Z A).Domain,v.val=w∧l.val=L∧h.val=H∧Turns W v l h)
    (cr:M.mem c R) (dec:Gs_decode_d J w T idx c σ)
    (sc:VpHCStrategyCode Z w o f g R S L H idx c s)
    (xr:M.mem x R) (cx:RelLe S c x) (xd:RelDegree R S x d) :
    ∃ a,VpHCReadValue Z w o f g R S L H c σ d a ∧ Entry_d M d a s := by
  obtain ⟨σ',code,sw⟩ := sc
  obtain rfl := re_unique_l J Z.1 code (gs_decode_re Z num dec)
  obtain ⟨r,rR,rx,follow,even⟩ := relative_play_split Z real words num cr xr dec cx clock uniform false
  obtain ⟨y,yR,t,tR,ey,et,yt,z,zR,b,bR,d',a,_,eb,td,da,hc⟩ := sw r rR follow
  have ye := re_unique_l J Z.1 ey even
  subst y
  have tr : RelLe S t r := clock_reindex_relative Z ((real.2 r).mp rR) clock uniform true et
  obtain rfl := (relative_degree_eq Z xr tR xd td).mpr ⟨yt,rel_le_trans Z tr rx⟩
  exact ⟨a,⟨x,xr,r,rR,t,tR,b,bR,cx,xd,follow,even,et,td,eb,hc⟩,da⟩

/-- A canonical replacement section computed solely from the strategy
and publicly fixed parameters. Invalid reads are assigned zero. -/
theorem vp_hc_rebuild_section {w o f g R S L H T idx c σ s D F B V X U z:M.Domain}
    (real:Baire_d J w R) (space:RelDegreeSpace R S D) (law:RelMartin R S D U)
    (ff:M.IsSetFunctionFromTo J F D B) (secs:RelSectionSet D F V X)
    (zero:∀ d a,Entry_d M d a F→M.mem z a) (zV:M.mem z V)
    (words:Fseq_space_d J w w T) (num:Gs_number_d J w T idx)
    (ix:Kc_index_d J w f g) (clock:Turns Z w L H)
    (uniform:∀ y A (seed:Seed (M:=M) S y A),
      let W:=la_model_zf_l A Z seed.transitive
      ∃ v l h:(relativeModel Z A).Domain,v.val=w∧l.val=L∧h.val=H∧Turns W v l h)
    (cr:M.mem c R) (dec:Gs_decode_d J w T idx c σ) (sX:M.mem s X)
    (sc:VpHCStrategyCode Z w o f g R S L H idx c s) :
    ∃ t,M.mem t X ∧ RelEq U s t ∧
      ∀ d a,Entry_d M d a t ↔ M.mem d D ∧
      ((M.mem a V ∧ (∃ b,Entry_d M d b F∧M.mem a b) ∧ VpHCReadValue Z w o f g R S L H c σ d a ∧
        (∀ b,VpHCReadValue Z w o f g R S L H c σ d b→b=a)) ∨
       ((¬∃ b,M.mem b V∧(∃ h,Entry_d M d h F∧M.mem b h)∧
          VpHCReadValue Z w o f g R S L H c σ d b∧
          (∀ h,VpHCReadValue Z w o f g R S L H c σ d h→h=b))∧a=z)) := by
  obtainₛ (point) t,tf,read := ⟪d∈D ↦ a∈V |
    (a∈V ∧ (∃ b,entry_sat_l(d,b,F)∧a∈b) ∧ VpHCReadValue(w,o,f,g,R,S,L,H,c,σ,d,a) ∧
       (∀ b,VpHCReadValue(w,o,f,g,R,S,L,H,c,σ,d,b)→b=a))∨
     ((¬∃ b,b∈V∧(∃ h,entry_sat_l(d,h,F)∧b∈h)∧VpHCReadValue(w,o,f,g,R,S,L,H,c,σ,d,b)∧
         (∀ h,VpHCReadValue(w,o,f,g,R,S,L,H,c,σ,d,h)→h=b))∧a=z)⟫ using J
  case value =>
    intro d dD
    by_cases h:∃ a,M.mem a V ∧ (∃ b,Entry_d M d b F∧M.mem a b) ∧
      VpHCReadValue Z w o f g R S L H c σ d a ∧
      (∀ b,VpHCReadValue Z w o f g R S L H c σ d b→b=a)
    · obtain ⟨a,ha⟩ := h
      exact ⟨a,ha.1,.inl ha,fun b hb=>hb.elim (fun v=>(ha.2.2.2 b v.2.2.1).symm) (fun v=>(v.1 ⟨a,ha⟩).elim)⟩
    · exact ⟨z,zV,.inr ⟨h,rfl⟩,fun a ha=>ha.elim (fun a=> (h ⟨_,a⟩).elim) (fun a=>a.2.symm)⟩
  have tX : M.mem t X := (secs t).mpr ⟨fn0_of_function_l K tf,fun d b a db da=>by
    rcases ((read d a).mp da).2 with h|h
    · obtain ⟨b',db',ab'⟩ := h.2.1
      exact ff.1.2 d b' b db' db ▸ ab'
    · exact h.2.symm ▸ zero d b db⟩
  obtainₛ C,cl := ⟪d∈D | ∃ a,entry_sat_l(d,a,s)∧entry_sat_l(d,a,t)⟫ using J
  have cu : M.mem C U := (law C).mpr ⟨fun d dc=>((cl d).mp dc).1,c,cr,fun x xr d cx degree=>by
    obtain ⟨a,ra,sa⟩ := vp_hc_read_complete Z real words num clock uniform cr dec sc xr cx degree
    have dD := (space d).mpr ⟨x,xr,degree⟩
    have aV := (fn0_function_l K ((secs s).mp sX).1).output_mem_of_pairMember sa
    obtain ⟨b,_,db⟩ := ff.2.2 d dD
    have low := ((secs s).mp sX).2 d b a db sa
    have unique v (rv:VpHCReadValue Z w o f g R S L H c σ d v) : v=a :=
      (fn0_function_l K ((secs s).mp sX).1).1.2 d v a (vp_hc_read_sound Z real num ix dec sc rv) sa
    exact (cl d).mpr ⟨dD,a,sa,(read d a).mpr ⟨dD,.inl ⟨aV,⟨b,db,low⟩,ra,unique⟩⟩⟩⟩
  exact ⟨t,tX,⟨C,cu,fun d dc=>((cl d).mp dc).2⟩,read⟩

#print axioms vp_hc_read_sound
#print axioms vp_hc_read_complete
#print axioms vp_hc_rebuild_section
end UltimateL.HODSeat.RelativeDegree
